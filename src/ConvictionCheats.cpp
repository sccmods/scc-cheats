// ConvictionCheats - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe 1.04).
//
//   God key        god mode on / off: you can't die (the game's own godmode flag), health refilled
//   Invisible key  invisible on / off: enemies can't perceive you (the game's own invisible flag)
//
// Both flags are the ones the level scripts use (SEQ jobs SetGodmode / SetInvisible), so the game
// handles them everywhere it already checks them:
//   * godmode   EPawn +0x698 bit 0x1. Job SetGodmode execute 0x4D60AF writes it; IsGodMode 0x4AA5F6
//               (also +0x680 bit 0x4000000) is read by the health code: a hit that would kill the player
//               pawn sets health to 1 instead (0x4CFF1B), and regen uses RegenDelayGodMode. Health is the
//               float [[pawn+0x668]+0x50] (the Cheat Engine table's "Bulletproof").
//   * invisible Actor +0x3D4 bit 0x40000. Job SetInvisible execute 0x4D61C9 writes it; IsInvisible
//               (AEPawn vtable +0x618, 0x4AA63F; also +0x680 bit 0x2000000) and the AI perception code
//               (0x53ACF1, 0x64CAB8, 0x64DE29, 0x65AF33) skip a pawn that has it.
// The plugin sets them on the local player's pawn (controller +0x388) from the engine tick (UGameEngine
// vtable 0x10B7FEC +0x5C, chained if another plugin wrapped it first), so the game thread does every
// write. A flag the plugin did not set (a level script set it) is never cleared by the plugin.
//
// Pose diagnostics ([Diagnostics] Pose=1, off by default: it probes ~2,200 fields per tick): while invisible, the log records every change of the player's
// state objects (class names from RTTI), the weapon / stance bit fields (pawn +0xA3C / +0xA40 / +0xA44,
// gun-up override +0xC22) and the fire byte (controller +0x60C). It is there to find what puts Sam in
// the automatic near-enemy pose, so a later version can suppress it while invisible. The weapon-raise
// logic that was checked (UMovementState +0x1E8 0x6FAE4D, gun-up override +0xC22: 1 = forced down,
// 2 = forced up) only reacts to aiming / firing, not to enemies.
//
// Co-op / online: the game runs a lockstep simulation, so a flag set on one machine only desyncs the
// session. In a networked session the cheats are never applied (flags the plugin set are cleared) and
// the keys are ignored; they come back when the session ends.
//
// Every address is checked against its expected bytes first; on any mismatch nothing is patched.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <share.h>
#define SCC_LOG_LOCK  // Log() serialises on g_logLock
#include "scc.h"

using scc::g_log;
using scc::g_logLock;
using scc::g_pid;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::ParseKey;
using scc::GameIsForeground;
using scc::CheckBytes;
using scc::PatchSlot;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses (Conviction_game.exe, image base 0x400000, no ASLR)
// ---------------------------------------------------------------------------------------------
constexpr DWORD VT_GameEngine = 0x010B7FEC;
constexpr DWORD SLOT_Tick = 0x5C;                // void __thiscall(engine, float dt), ret 4
constexpr DWORD FN_Tick = 0x0079F0D9;
constexpr DWORD SLOT_LocalController = 0x128;    // APlayerController* __thiscall(engine)
constexpr DWORD FN_LocalController = 0x00796F8A;
constexpr DWORD G_NetSession = 0x0142DFC4;       // != 0: networked lockstep session

constexpr DWORD PC_Pawn = 0x388;                 // controller -> pawn
constexpr DWORD PC_Fire = 0x60C;                 // controller byte: fire input (UMovementState / 0x6EB8BA)
constexpr DWORD ACTOR_Flags64 = 0x64;            // bit 0x100000: player pawn
constexpr DWORD ACTOR_Bools3D4 = 0x3D4;          // bit 0x40000: invisible
constexpr DWORD BIT_Invisible = 0x40000;
constexpr DWORD PAWN_Bools698 = 0x698;           // bit 0x1: godmode
constexpr DWORD BIT_God = 0x1;
constexpr DWORD PAWN_Health = 0x668;             // health component; float health at +0x50
constexpr DWORD HEALTH_Value = 0x50;
constexpr DWORD PAWN_A3C = 0xA3C, PAWN_A40 = 0xA40, PAWN_A44 = 0xA44, PAWN_GunOverride = 0xC22;

struct Sig {
    DWORD va;
    const char* hex;
    const char* what;
};
const Sig kSigs[] = {
    {FN_LocalController, "8B 81 9C 01 00 00 56 33 F6 3B C6 75", "GetLocalController"},
    {FN_Tick, "55 8D 6C 24 8C 81 EC 0C 01 00 00 53 56 57 33 FF", "UGameEngine::Tick"},
    // SetGodmode execute: [target+0x698] bit 0 = job flag
    {0x004D60AF, "83 79 38 00 74 12 8B 41 38 8B 51 3C 05 98 06 00 00 33 10 83 E2 01", "SEQ SetGodmode"},
    // SetInvisible execute: [target+0x3D4] bit 0x40000 = job flag
    {0x004D61C9, "83 79 38 00 74 18 8B 41 38 8B 51 3C C1 E2 12 05 D4 03 00 00 33 10 81 E2 00 00 04 00", "SEQ SetInvisible"},
    // IsGodMode: +0x680 & 0x4000000 || +0x698 & 1
    {0x004AA5F6, "33 C0 40 F7 81 80 06 00 00 00 00 00 04 75 0A 84 81 98 06 00 00", "IsGodMode"},
    // IsInvisible: +0x3D4 & 0x40000
    {0x004AA63F, "F7 81 D4 03 00 00 00 00 04 00", "IsInvisible"},
    // health: a lethal hit on a godmode player pawn leaves health at 1
    {0x004CFF62, "57 8B 7E 5C 8B CF E8 89 A6 FD FF 85 C0 74 0E F7 47 64 00 00 10 00", "health: godmode test"},
};

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
struct Config {
    int keyGod = VK_F10;
    int keyInvisible = VK_F12;
    int modifier = 0;
    bool startGod = false;
    bool startInvisible = false;
    bool refillHealth = true;
    bool beep = true;
    bool log = true;
    bool diagPose = false;
};
Config g_cfg;
char g_dir[MAX_PATH];

void LoadConfig() {
    char ini[MAX_PATH], buf[64];
    snprintf(ini, sizeof(ini), "%s\\ConvictionCheats.ini", g_dir);
    auto key = [&](const char* name, const char* def) {
        GetPrivateProfileStringA("Keys", name, def, buf, sizeof(buf), ini);
        return ParseKey(buf);
    };
    g_cfg.keyGod = key("God", "F10");
    g_cfg.keyInvisible = key("Invisible", "F12");
    g_cfg.modifier = key("Modifier", "None");
    g_cfg.startGod = GetPrivateProfileIntA("Cheats", "God", 0, ini) != 0;
    g_cfg.startInvisible = GetPrivateProfileIntA("Cheats", "Invisible", 0, ini) != 0;
    g_cfg.refillHealth = GetPrivateProfileIntA("Cheats", "RefillHealth", 1, ini) != 0;
    g_cfg.beep = GetPrivateProfileIntA("Cheats", "Beep", 1, ini) != 0;
    g_cfg.log = GetPrivateProfileIntA("Cheats", "Log", 1, ini) != 0;
    g_cfg.diagPose = GetPrivateProfileIntA("Diagnostics", "Pose", 0, ini) != 0;
}

inline DWORD& U32(BYTE* p, DWORD off) { return *reinterpret_cast<DWORD*>(p + off); }
inline BYTE* PTR(BYTE* p, DWORD off) { return reinterpret_cast<BYTE*>(U32(p, off)); }
inline float& F32(BYTE* p, DWORD off) { return *reinterpret_cast<float*>(p + off); }

using TickFn = void(__fastcall*)(BYTE* eng, void*, float dt);
using PtrFn = BYTE*(__fastcall*)(BYTE* self, void*);
TickFn g_origTick = reinterpret_cast<TickFn>(FN_Tick);

// True in a networked session. Treated as networked if the flag can't be read.
bool Networked() {
    __try {
        return *reinterpret_cast<volatile DWORD*>(G_NetSession) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return true;
    }
}

void Beep2(bool on) {
    if (g_cfg.beep) MessageBeep(on ? MB_ICONASTERISK : MB_ICONHAND);
}

// ---------------------------------------------------------------------------------------------
// Cheat state (game thread only)
// ---------------------------------------------------------------------------------------------
bool g_god = false;
bool g_invisible = false;
bool g_prevKey[2] = {};
bool g_warnedNet = false;

// The pawn the flags were applied to, and which bits the plugin set itself (only those are cleared).
BYTE* g_pawn = nullptr;
bool g_setGod = false;
bool g_setInvisible = false;
float g_maxHealth = 0.f;

// Class name of a polymorphic object from its MSVC RTTI ("UMovementState"), or nullptr.
const char* ClassName(BYTE* obj) {
    __try {
        if (!obj) return nullptr;
        DWORD vt = U32(obj, 0);
        if (vt < 0x00F00000 || vt >= 0x01400000) return nullptr;
        BYTE* col = reinterpret_cast<BYTE*>(*reinterpret_cast<DWORD*>(vt - 4));
        if (reinterpret_cast<DWORD>(col) < 0x00F00000 || reinterpret_cast<DWORD>(col) >= 0x01400000) return nullptr;
        BYTE* td = PTR(col, 0xC);
        if (reinterpret_cast<DWORD>(td) < 0x00F00000 || reinterpret_cast<DWORD>(td) >= 0x01600000) return nullptr;
        const char* n = reinterpret_cast<const char*>(td + 8);
        if (n[0] != '.' || n[1] != '?' || n[2] != 'A') return nullptr;
        return n + 4;  // skip ".?AV"
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return nullptr;
    }
}

// ---------------------------------------------------------------------------------------------
// Pose diagnostics: log changes of the player's state objects and stance bits while invisible
// ---------------------------------------------------------------------------------------------
constexpr DWORD kScanLo = 0x300, kScanHi = 0x1400;  // controller / pawn ranges searched for state objects
constexpr int kSlots = (kScanHi - kScanLo) / 4;
DWORD g_ctrlVt[kSlots], g_pawnVt[kSlots];  // vtable of the object at each pointer field (0 = none)
DWORD g_bits[5];
bool g_diagPrimed = false;
int g_diagLines = 0;
DWORD g_diagSecond = 0;

bool DiagBudget() {
    DWORD s = GetTickCount() / 1000;
    if (s != g_diagSecond) {
        g_diagSecond = s;
        g_diagLines = 0;
    }
    return ++g_diagLines <= 40;
}

// A field that points to a player state object: an object with a vtable in the exe whose +0x5C is the pawn.
DWORD StateVt(BYTE* p, BYTE* pawn) {
    __try {
        DWORD a = reinterpret_cast<DWORD>(p);
        if (a < 0x10000 || (a & 3)) return 0;
        DWORD vt = U32(p, 0);
        if (vt < 0x00F00000 || vt >= 0x01300000) return 0;
        if (PTR(p, 0x5C) != pawn) return 0;
        return vt;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

void DiagScan(BYTE* base, BYTE* pawn, DWORD* store, const char* who, bool report) {
    for (int i = 0; i < kSlots; ++i) {
        DWORD off = kScanLo + 4 * i;
        DWORD vt = 0;
        BYTE* obj = nullptr;
        __try {
            obj = PTR(base, off);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            obj = nullptr;
        }
        if (obj && obj != pawn) vt = StateVt(obj, pawn);
        if (vt != store[i]) {
            if (report && DiagBudget()) {
                Log("  pose: %s+0x%03lX %08lX -> %08lX %s", who, off, store[i], vt,
                    vt ? (ClassName(obj) ? ClassName(obj) : "?") : "(none)");
            }
            store[i] = vt;
        }
    }
}

void DiagTick(BYTE* pc, BYTE* pawn, bool report) {
    __try {
        DWORD bits[5] = {U32(pawn, PAWN_A3C), U32(pawn, PAWN_A40), U32(pawn, PAWN_A44),
                         (DWORD) * (pawn + PAWN_GunOverride), (DWORD) * (pc + PC_Fire)};
        static const char* kNames[5] = {"pawn+A3C", "pawn+A40", "pawn+A44", "pawn+C22", "ctrl+60C"};
        for (int i = 0; i < 5; ++i) {
            if (bits[i] != g_bits[i] && report && g_diagPrimed && DiagBudget())
                Log("  pose: %s %08lX -> %08lX (changed bits %08lX)", kNames[i], g_bits[i], bits[i], g_bits[i] ^ bits[i]);
            g_bits[i] = bits[i];
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    DiagScan(pc, pawn, g_ctrlVt, "ctrl", report && g_diagPrimed);
    DiagScan(pawn, pawn, g_pawnVt, "pawn", report && g_diagPrimed);
    if (!g_diagPrimed) {
        g_diagPrimed = true;
        Log("  pose: watching player %p / controller %p", pawn, pc);
        for (int i = 0; i < kSlots; ++i) {
            if (g_ctrlVt[i]) Log("  pose: ctrl+0x%03lX %s", kScanLo + 4 * i, ClassName(PTR(pc, kScanLo + 4 * i)));
            if (g_pawnVt[i]) Log("  pose: pawn+0x%03lX %s", kScanLo + 4 * i, ClassName(PTR(pawn, kScanLo + 4 * i)));
        }
        Log("  pose: pawn+A3C %08lX A40 %08lX A44 %08lX C22 %lu ctrl+60C %lu", g_bits[0], g_bits[1], g_bits[2],
            g_bits[3], g_bits[4]);
    }
}

// ---------------------------------------------------------------------------------------------
// Applying the flags
// ---------------------------------------------------------------------------------------------
void ApplyFlag(BYTE* pawn, DWORD off, DWORD bit, bool want, bool& setByUs, const char* what) {
    DWORD& v = U32(pawn, off);
    bool has = (v & bit) != 0;
    if (want && !has) {
        v |= bit;
        setByUs = true;
        Log("%s on (pawn %p)", what, pawn);
    } else if (!want && has && setByUs) {
        v &= ~bit;
        setByUs = false;
        Log("%s off (pawn %p)", what, pawn);
    } else if (!want && setByUs) {
        setByUs = false;  // someone else cleared it
    }
}

void Apply(BYTE* eng) {
    BYTE* pc = nullptr;
    BYTE* pawn = nullptr;
    __try {
        pc = reinterpret_cast<PtrFn>(FN_LocalController)(eng, nullptr);
        pawn = pc ? PTR(pc, PC_Pawn) : nullptr;
        if (pawn && !(U32(pawn, ACTOR_Flags64) & 0x100000)) pawn = nullptr;  // not a player pawn
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        pawn = nullptr;
    }
    if (pawn != g_pawn) {
        // A new pawn (map load, checkpoint respawn): the old one is gone, nothing to restore on it.
        g_pawn = pawn;
        g_setGod = g_setInvisible = false;
        g_maxHealth = 0.f;
        g_diagPrimed = false;
        memset(g_ctrlVt, 0, sizeof(g_ctrlVt));
        memset(g_pawnVt, 0, sizeof(g_pawnVt));
        if (pawn) Log("Player pawn %p (controller %p)", pawn, pc);
    }
    if (!pawn) return;

    bool net = Networked();
    bool allowed = !net;
    if (net && (g_god || g_invisible) && !g_warnedNet) {
        g_warnedNet = true;
        Log("Networked session: cheats are not applied (they would desync the session)");
    }
    if (!net) g_warnedNet = false;

    __try {
        ApplyFlag(pawn, PAWN_Bools698, BIT_God, allowed && g_god, g_setGod, "God mode");
        ApplyFlag(pawn, ACTOR_Bools3D4, BIT_Invisible, allowed && g_invisible, g_setInvisible, "Invisible");

        BYTE* health = PTR(pawn, PAWN_Health);
        if (health) {
            float h = F32(health, HEALTH_Value);
            if (h > g_maxHealth && h < 100000.f) g_maxHealth = h;
            // God mode keeps you alive at 1; refill so the low-health effects don't stay on.
            if (allowed && g_god && g_cfg.refillHealth && g_maxHealth > 0.f && h > 0.f && h < g_maxHealth)
                F32(health, HEALTH_Value) = g_maxHealth;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }

    if (g_cfg.diagPose) {
        if (allowed && g_invisible) DiagTick(pc, pawn, true);
        else g_diagPrimed = false;
    }
}

void PollKeys() {
    const int keys[2] = {g_cfg.keyGod, g_cfg.keyInvisible};
    bool fg = GameIsForeground() && !Networked();  // keys do nothing in a networked session
    bool mod = !g_cfg.modifier || (GetAsyncKeyState(g_cfg.modifier) & 0x8000);
    for (int i = 0; i < 2; ++i) {
        bool down = fg && keys[i] && (GetAsyncKeyState(keys[i]) & 0x8000);
        if (down && !g_prevKey[i] && mod) {
            bool& flag = i == 0 ? g_god : g_invisible;
            flag = !flag;
            Log("%s key: %s", i == 0 ? "God" : "Invisible", flag ? "ON" : "off");
            Beep2(flag);
        }
        g_prevKey[i] = down;
    }
}

bool g_tickSeen = false;

void __fastcall Hook_Tick(BYTE* eng, void* edx, float dt) {
    if (!g_tickSeen) {
        g_tickSeen = true;
        Log("Engine tick running (engine %p)", eng);
    }
    __try {
        PollKeys();
        Apply(eng);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    g_origTick(eng, edx, dt);
}

// ---------------------------------------------------------------------------------------------
// Install
// ---------------------------------------------------------------------------------------------
bool Install() {
    bool ok = true;
    for (const Sig& s : kSigs)
        if (!CheckBytes(s.va, s.hex)) {
            Log("Signature mismatch at %08lX (%s)", s.va, s.what);
            ok = false;
        }
    const DWORD* vt = reinterpret_cast<const DWORD*>(VT_GameEngine);
    if (vt[SLOT_LocalController / 4] != FN_LocalController) {
        Log("UGameEngine vtable does not match");
        ok = false;
    }
    DWORD tick = vt[SLOT_Tick / 4];
    if (tick != FN_Tick) {
        if (tick >= 0x400000 && tick < 0x1600000) {
            Log("UGameEngine::Tick slot holds %08lX, expected %08lX", tick, FN_Tick);
            ok = false;
        } else {
            Log("UGameEngine::Tick already wrapped by another plugin (%08lX): chaining", tick);
        }
    }
    if (!ok) return false;
    g_origTick = reinterpret_cast<TickFn>(tick);
    return PatchSlot(VT_GameEngine, SLOT_Tick, reinterpret_cast<void*>(&Hook_Tick));
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);

    if (!IsGameProcess()) return TRUE;

    InitializeCriticalSection(&g_logLock);
    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    LoadConfig();
    if (g_cfg.log) {
        g_log = OpenLog(g_dir, "ConvictionCheats");
    }
    g_pid = GetCurrentProcessId();
    g_god = g_cfg.startGod;
    g_invisible = g_cfg.startInvisible;
    Log("ConvictionCheats 1 loaded: God=0x%X Invisible=0x%X Modifier=0x%X start God=%d Invisible=%d "
        "RefillHealth=%d Diagnostics.Pose=%d",
        g_cfg.keyGod, g_cfg.keyInvisible, g_cfg.modifier, g_god, g_invisible, g_cfg.refillHealth, g_cfg.diagPose);
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    Log("Hooks installed");
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// Keys, RefillHealth and Beep are read when used. [Cheats] God / Invisible only set the state the
// cheats start in, so the current on/off state is kept (they apply at the next game start).
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_dir[0]) return 1;
    LoadConfig();
    Log("Settings reloaded (Conviction.Sync): God=0x%X Invisible=0x%X Modifier=0x%X RefillHealth=%d "
        "Diagnostics.Pose=%d (cheats now God=%d Invisible=%d)",
        g_cfg.keyGod, g_cfg.keyInvisible, g_cfg.modifier, g_cfg.refillHealth, g_cfg.diagPose, g_god, g_invisible);
    return 1;
}
