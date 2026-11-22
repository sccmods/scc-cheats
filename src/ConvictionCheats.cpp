// ConvictionCheats - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe:
// retail 1.04 and the Ubisoft Connect 2015 build; any other build is left alone).
//
//   God key            god mode on / off: you can't die (the game's own godmode flag), health refilled
//   Invisible key      invisible on / off: enemies can't perceive you (the game's own invisible flag)
//   UnlimitedAmmo      carried guns never use reserve ammo (weapon flag m_bUnlimitedAmmo)
//   NoReload           carried guns never empty their magazine (weapon flag the fire path checks)
//   ExecuteReady       Mark & Execute without execution tokens (mark manager flag)
//   UnlimitedGadgets   gadgets refill to full after one is used (the weapon stash refill)
//   Undetectable       guards' vision is off, first detection skipped (two code patches)
//   FreeUpgrades       buying upgrades costs no P.E.C. points (one code patch)
//   PortableEMP key    fires the carried portable EMP
//   AddPoints key      adds P.E.C. points to the profile
//   UnlockAll          unlocks every P.E.C. item of the profile except weapon upgrades (Ubisoft Connect)
//   CompleteChallenges completes every P.E.C. challenge of the profile, with its points (Ubisoft Connect)
//
// God / Invisible use the level scripts' flags (SEQ jobs SetGodmode / SetInvisible):
//   * godmode   EPawn +0x698 bit 0x1. Job SetGodmode execute 0x4D60AF writes it; IsGodMode 0x4AA5F6
//               (also +0x680 bit 0x4000000) is read by the health code: a hit that would kill the player
//               pawn sets health to 1 instead (0x4CFF1B), and regen uses RegenDelayGodMode. Health is the
//               float [[pawn+0x668]+0x50] (the Cheat Engine table's "Bulletproof").
//   * invisible Actor +0x3D4 bit 0x40000. Job SetInvisible execute 0x4D61C9 writes it; IsInvisible
//               (AEPawn vtable +0x618, 0x4AA63F; also +0x680 bit 0x2000000) and the AI perception code
//               (0x53ACF1, 0x64CAB8, 0x64DE29, 0x65AF33) skip a pawn that has it.
// Everything runs from the engine tick (UGameEngine vtable 0x10B7FEC +0x5C, chained if another plugin
// wrapped it first), so the game thread does every write. A flag the plugin did not set (a level script
// or the weapon's tuning set it) is never cleared by the plugin. Code patches are restored when off.
// Addresses and offsets: notes\cheats.md (retail 1.04 addresses above; the Ubisoft Connect ones are in
// the tables below).
//
// Pose diagnostics ([Diagnostics] Pose=1, off by default: it probes ~2,200 fields per tick): while invisible, the log records every change of the player's
// state objects (class names from RTTI), the weapon / stance bit fields (pawn +0xA3C / +0xA40 / +0xA44,
// gun-up override +0xC22) and the fire byte (controller +0x60C). It is there to find what puts Sam in
// the automatic near-enemy pose, so a later version can suppress it while invisible. The weapon-raise
// logic that was checked (UMovementState +0x1E8 0x6FAE4D, gun-up override +0xC22: 1 = forced down,
// 2 = forced up) only reacts to aiming / firing, not to enemies.
//
// Co-op / online: the game runs a lockstep simulation, so a cheat on one machine only desyncs the
// session. In a networked session the cheats are never applied (flags the plugin set are cleared, code
// patches restored) and the keys are ignored; they come back when the session ends.
//
// Every address is checked against its expected bytes first. A mismatch in the core signatures patches
// nothing; a mismatch in a feature's signatures only disables that feature.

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
using scc::WriteCodeAtomic;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses (Conviction_game.exe, image base 0x400000, no ASLR): scc::VA(retail 1.04, Ubisoft
// Connect 2015), 0 on any other build (Install refuses it).
// ---------------------------------------------------------------------------------------------
const DWORD VT_GameEngine = scc::VA(0x010B7FEC, 0x010B8044);
constexpr DWORD SLOT_Tick = 0x5C;                // void __thiscall(engine, float dt), ret 4
const DWORD FN_Tick = scc::VA(0x0079F0D9, 0x0079F601);
constexpr DWORD SLOT_LocalController = 0x128;    // APlayerController* __thiscall(engine)
const DWORD FN_LocalController = scc::VA(0x00796F8A, 0x00797210);
const DWORD G_NetSession = scc::VA(0x0142DFC4, 0x0142F084);  // != 0: networked lockstep session

constexpr DWORD PC_Pawn = 0x388;                 // controller -> pawn
constexpr DWORD PC_Fire = 0x60C;                 // controller byte: fire input (UMovementState / 0x6EB8BA)
constexpr DWORD PC_MarkManager = 0x11F0;         // UEPLMarkManager
constexpr DWORD ACTOR_Flags64 = 0x64;            // bit 0x100000: player pawn
constexpr DWORD ACTOR_Level = 0x130;             // ALevelInfo
constexpr DWORD LEVEL_Time = 0x688;              // float TimeSeconds
constexpr DWORD ACTOR_Bools3D4 = 0x3D4;          // bit 0x40000: invisible
constexpr DWORD BIT_Invisible = 0x40000;
constexpr DWORD PAWN_Bools698 = 0x698;           // bit 0x1: godmode
constexpr DWORD BIT_God = 0x1;
constexpr DWORD PAWN_Health = 0x668;             // health component; float health at +0x50
constexpr DWORD HEALTH_Value = 0x50;
constexpr DWORD PAWN_Weapon = 0x664;             // weapon in hand
constexpr DWORD PAWN_Inventory = 0x11F4;
constexpr DWORD PAWN_A3C = 0xA3C, PAWN_A40 = 0xA40, PAWN_A44 = 0xA44, PAWN_GunOverride = 0xC22;

// Inventory: +0x2C pawn, +0x34 / +0x38 gadget stacks (data / count), +0x48 / +0x4C the two guns.
constexpr DWORD INV_Pawn = 0x2C, INV_Stacks = 0x34, INV_NumStacks = 0x38, INV_Gun1 = 0x48, INV_Gun2 = 0x4C;
// Gadget stack: +0x28 byte type, +0x2C / +0x30 item actors (data / count).
constexpr DWORD STACK_Type = 0x28, STACK_Items = 0x2C, STACK_Count = 0x30;
constexpr BYTE GADGET_PortableEMP = 0xD;

constexpr DWORD WPN_Owner = 0x7C;
constexpr DWORD WPN_Flags854 = 0x854, BIT_Unlimited = 0x40;  // m_bUnlimitedAmmo (0x53CEBF)
constexpr DWORD WPN_Flags85C = 0x85C, BIT_NoMagUse = 0x200;  // fire path skips the magazine dec (0x53F944)

const DWORD VT_MarkManager = scc::VA(0x010A9A9C, 0x010A9AF4);
constexpr DWORD MM_Flags = 0xC0, BIT_ExecNoTokens = 0x20;    // CanExecute 0x77422A

// AGI_PortableEMP: +0x7EC bit 1 malfunction (story), bit 2 on; +0x800 charges; +0x82C / +0x830 energy / max.
constexpr DWORD EMP_State = 0x7EC, EMP_Charges = 0x800, EMP_Energy = 0x82C, EMP_EnergyMax = 0x830;
const DWORD FN_EmpSetActive = scc::VA(0x00544EDC, 0x005456DC);   // void __thiscall(item, bool on), ret 4
const DWORD FN_RefillGadgets = scc::VA(0x005A949F, 0x005A96BC);  // void __thiscall(inventory): the weapon stash refill
const DWORD FN_GetProfile = scc::VA(0x0051895F, 0x0051902C);     // profile* __thiscall(controller)
constexpr DWORD PROF_Points = 0x5C, PROF_Earned = 0x60;

// Unlock all / complete challenges: mapped on the Ubisoft Connect exe only (0 on retail 1.04).
// Profile: UEChallengeProfile / UEChallengeProfileExternal; +0x44 P.E.C. inventory (vtable +0x5C,
// 0x43163F), +0x4C / +0x50 its challenge and achievement objects (data / count, serialised by
// 0x4ED250), +0x5C / +0x60 points.
const DWORD VT_ChProfile = scc::VA(0, 0x00F5FC84);
const DWORD VT_ChProfileExt = scc::VA(0, 0x00F5FD3C);
const DWORD VT_PecInventory = scc::VA(0, 0x00F623BC);
constexpr DWORD PROF_Inventory = 0x44, PROF_Challenges = 0x4C, PROF_NumChallenges = 0x50;
// Challenge (UEChallengeBase 0xF4D92C and its subclasses): +0x30 byte level, +0x34 byte stages (0 or
// 2), +0x35 byte id, +0x40 / +0x44 / +0x48 progress thresholds, +0x4C / +0x50 / +0x54 rewards, +0x58
// progress (the only saved field). Vtable +0x154 level from progress (0x4CD5F7), +0x158 state
// (0x4CD613), +0x168 recompute level / state from progress (0x4CD755, the load does the same), +0x184
// returns 1 on achievements (0 = challenge), +0x194 returns 1 on challenges.
constexpr DWORD CH_Level = 0x30, CH_Stages = 0x34, CH_Id = 0x35, CH_Thr = 0x40, CH_Reward = 0x4C, CH_Progress = 0x58;
constexpr DWORD SLOT_ChLevel = 0x154, SLOT_ChState = 0x158, SLOT_ChRecompute = 0x168, SLOT_ChIsAchievement = 0x184,
                SLOT_ChIsChallenge = 0x194;
const DWORD FN_ChLevel = scc::VA(0, 0x004CD5F7);
const DWORD FN_ChState = scc::VA(0, 0x004CD613);
const DWORD FN_ChRecompute = scc::VA(0, 0x004CD755);
const DWORD FN_Return0 = scc::VA(0, 0x004C8B61);  // xor eax,eax / ret
const DWORD FN_Return1 = scc::VA(0, 0x0060EF39);  // xor eax,eax / inc eax / ret

// P.E.C. inventory record lists: data / count offsets, record size, flags offset (bit 0 = unlocked;
// the game's setters, inventory vtable +0x5C..+0x74, set it). The weapon-upgrade list (+0x98 / +0x9C,
// 0x14-byte records, setter vtable +0x70 0x4F1888, lock query +0x88) is left alone.
struct PecList {
    DWORD data, count, size, flags;
    const char* what;
};
const PecList kPecLists[] = {
    {0x68, 0x6C, 0x1C, 0x0C, "uniforms"},                     // setter +0x5C 0x4F16A5, query +0x78
    {0x58, 0x5C, 0x14, 0x08, "weapons"},                      // setter +0x60 0x4F16EF, query +0x7C
    {0x78, 0x7C, 0x10, 0x04, "gadgets and items"},            // setter +0x64 0x4F1739, query +0x80
    {0xA8, 0xAC, 0x18, 0x08, "uniform variants"},             // setter +0x68 0x4F1783, query +0x8C
    {0xB8, 0xBC, 0x18, 0x08, "uniform accessories"},          // setter +0x74 0x4F17DA, query +0x90
    {0x88, 0x8C, 0x14, 0x08, "gadget and uniform upgrades"},  // setter +0x6C 0x4F1831, query +0x84
};

// hex: the retail 1.04 bytes; ubiHex: the Ubisoft Connect bytes where they differ (a call's rel32),
// null = the same bytes.
struct Sig {
    DWORD va;
    const char* hex;
    const char* what;
    const char* ubiHex;
};
const char* SigHex(const Sig& s) {
    return scc::GameBuild() == scc::BUILD_UBI2015 && s.ubiHex ? s.ubiHex : s.hex;
}
const Sig kSigs[] = {
    {FN_LocalController, "8B 81 9C 01 00 00 56 33 F6 3B C6 75", "GetLocalController"},
    {FN_Tick, "55 8D 6C 24 8C 81 EC 0C 01 00 00 53 56 57 33 FF", "UGameEngine::Tick"},
    // SetGodmode execute: [target+0x698] bit 0 = job flag
    {scc::VA(0x004D60AF, 0x004D6469), "83 79 38 00 74 12 8B 41 38 8B 51 3C 05 98 06 00 00 33 10 83 E2 01", "SEQ SetGodmode"},
    // SetInvisible execute: [target+0x3D4] bit 0x40000 = job flag
    {scc::VA(0x004D61C9, 0x004D6583), "83 79 38 00 74 18 8B 41 38 8B 51 3C C1 E2 12 05 D4 03 00 00 33 10 81 E2 00 00 04 00", "SEQ SetInvisible"},
    // IsGodMode: +0x680 & 0x4000000 || +0x698 & 1
    {scc::VA(0x004AA5F6, 0x004AA9EC), "33 C0 40 F7 81 80 06 00 00 00 00 00 04 75 0A 84 81 98 06 00 00", "IsGodMode"},
    // IsInvisible: +0x3D4 & 0x40000
    {scc::VA(0x004AA63F, 0x004AAA35), "F7 81 D4 03 00 00 00 00 04 00", "IsInvisible"},
    // health: a lethal hit on a godmode player pawn leaves health at 1 (call IsGodMode)
    {scc::VA(0x004CFF62, 0x004D0351), "57 8B 7E 5C 8B CF E8 89 A6 FD FF 85 C0 74 0E F7 47 64 00 00 10 00", "health: godmode test",
     "57 8B 7E 5C 8B CF E8 90 A6 FD FF 85 C0 74 0E F7 47 64 00 00 10 00"},
};

// Optional features: each needs all of its signatures.
enum Feat { F_Ammo, F_Execute, F_Gadgets, F_Emp, F_Points, F_FreeUpgrades, F_Undetectable, F_Unlock, F_Challenges, F_Count };
struct FeatSig {
    Feat f;
    Sig s;
};
const FeatSig kFeatSigs[] = {
    {F_Ammo, {scc::VA(0x0053F944, 0x00540053), "66 F7 83 5C 08 00 00 00 02 75 06 FF 8B 2C 08 00 00", "fire: +0x85C & 0x200 skips magazine dec"}},
    {F_Ammo, {scc::VA(0x0053CEBF, 0x0053D5EE), "F6 81 54 08 00 00 40 75 19 8B 81 30 01 00 00", "IsUnlimited: +0x854 & 0x40"}},
    {F_Execute, {scc::VA(0x0077422A, 0x0077457E), "F6 81 C0 00 00 00 20 75 07 33 C0 39 41 5C 7E 03 33 C0 40 C3", "CanExecute: +0xC0 & 0x20 || tokens"}},
    {F_Execute, {scc::VA(0x00774587, 0x007748DB), "8B 41 5C 48 85 C0 7F 02 33 C0 89 41 5C C3", "token -1 clamped at 0"}},
    {F_Gadgets, {FN_RefillGadgets, "55 8B EC 83 EC 24 53 56 57 33 DB 53 53 53 8B F1 53 6A 2E 89 75 F4", "Inventory RefillGadgets"}},
    {F_Gadgets, {scc::VA(0x005A926D, 0x005A948A), "8B 51 38 56 33 F6 85 D2 57 7E 1E 8B 49 34 8B C1", "Inventory FindStack: +0x34 / +0x38"}},
    {F_Emp, {FN_EmpSetActive, "55 8B EC 83 EC 0C 80 7D 08 00 53 56 57 8B D9 74 19 F3 0F 10 83 2C 08 00 00 0F 2E 83", "PortableEMP SetActive"}},
    {F_Emp, {scc::VA(0x00761055, 0x0076139D), "56 8B F1 8B 8E 20 01 00 00 8B 81 EC 07 00 00 A8 01 74 0D A8 02 75 09", "UsePortableEMP begin: +0x7EC bits"}},
    {F_Emp, {scc::VA(0x005A926D, 0x005A948A), "8B 51 38 56 33 F6 85 D2 57 7E 1E 8B 49 34 8B C1", "Inventory FindStack: +0x34 / +0x38"}},
    // GetProfile: call GetEngine
    {F_Points, {FN_GetProfile, "53 56 57 8B D9 E8 FA A2 27 00 8B F8 8B CF", "GetProfile(controller)",
                "53 56 57 8B D9 E8 96 9E 27 00 8B F8 8B CF"}},
    {F_Points, {scc::VA(0x004ED331, 0x004ED710), "8B 45 F0 01 43 60 01 43 5C", "challenge reward: +0x60 / +0x5C"}},
    {F_FreeUpgrades, {scc::VA(0x0077B954, 0x0077BDDE), "F6 86 88 00 00 00 01 5F 5B 75 06 8B 46 74 29 45 5C", "upgrade buy: points -= price"}},
    {F_Undetectable, {scc::VA(0x00697424, 0x006976BE), "8B 87 EC 00 00 00 83 65 60 00 85 C0 89 45 50 0F 8E C6 08 00 00", "vision: target loop"}},
    {F_Undetectable, {scc::VA(0x006BA9E5, 0x006BAE85), "8D BB 98 0A 00 00 F6 07 06 75 65 8B 46 74", "perception: first detection"}},
    // Unlock all: GetProfile, profile +0x44 inventory, the six record finders (offsets, record size)
    // and the setters' flag writes. Ubisoft Connect only.
    {F_Unlock, {FN_GetProfile, "53 56 57 8B D9 E8 FA A2 27 00 8B F8 8B CF", "GetProfile(controller)",
                "53 56 57 8B D9 E8 96 9E 27 00 8B F8 8B CF"}},
    {F_Unlock, {scc::VA(0, 0x0043163F), "8B 41 44 C3", "profile +0x44: P.E.C. inventory"}},
    {F_Unlock, {scc::VA(0, 0x004F027B), "8B 51 6C 56 33 C0 85 D2 57 7E 16 8B 49 68 8B F1 0F B6 3E 3B 7C 24 0C 74 0F 40 83 C6 1C", "find uniform: +0x68 / +0x6C, 0x1C"}},
    {F_Unlock, {scc::VA(0, 0x004F02AA), "8B 51 5C 56 33 C0 85 D2 57 7E 16 8B 49 58 8B F1 0F B6 3E 3B 7C 24 0C 74 0F 40 83 C6 14", "find weapon: +0x58 / +0x5C, 0x14"}},
    {F_Unlock, {scc::VA(0, 0x004F02D9), "8B 51 7C 56 33 C0 85 D2 57 7E 16 8B 49 78 8B F1 0F B6 3E 3B 7C 24 0C 74 0F 40 83 C6 10", "find item: +0x78 / +0x7C, 0x10"}},
    {F_Unlock, {scc::VA(0, 0x004F0308), "56 8B B1 AC 00 00 00 33 C0 85 F6 57 7E 23 8B 89 A8 00 00 00 8B D1 0F B6 7A 01", "find: +0xA8 / +0xAC"}},
    {F_Unlock, {scc::VA(0, 0x004F0332), "83 C2 18", "find: +0xA8 records 0x18"}},
    {F_Unlock, {scc::VA(0, 0x004F0347), "56 8B B1 BC 00 00 00 33 C0 85 F6 57 7E 23 8B 89 B8 00 00 00 8B D1 0F B6 7A 01", "find: +0xB8 / +0xBC"}},
    {F_Unlock, {scc::VA(0, 0x004F0371), "83 C2 18", "find: +0xB8 records 0x18"}},
    {F_Unlock, {scc::VA(0, 0x004F0386), "56 8B B1 8C 00 00 00 33 C0 85 F6 57 7E 23 8B 89 88 00 00 00 8B D1 0F B6 7A 01", "find upgrade: +0x88 / +0x8C"}},
    {F_Unlock, {scc::VA(0, 0x004F03B0), "83 C2 14", "find upgrade: +0x88 records 0x14"}},
    {F_Unlock, {scc::VA(0, 0x004F16BF), "83 C0 0C 83 08 01", "unlock uniform: flags +0x0C |= 1"}},
    {F_Unlock, {scc::VA(0, 0x004F1709), "83 C0 08 83 08 01", "unlock weapon: flags +0x08 |= 1"}},
    {F_Unlock, {scc::VA(0, 0x004F1753), "83 C0 04 83 08 01", "unlock item: flags +0x04 |= 1"}},
    {F_Unlock, {scc::VA(0, 0x004F17A8), "83 C0 08 FF 75 08 83 08 01", "unlock +0xA8: flags +0x08 |= 1"}},
    {F_Unlock, {scc::VA(0, 0x004F17FF), "83 C0 08 FF 75 08 83 08 01", "unlock +0xB8: flags +0x08 |= 1"}},
    {F_Unlock, {scc::VA(0, 0x004F1856), "83 C0 08 FF 75 08 83 08 01", "unlock upgrade: flags +0x08 |= 1"}},
    // Complete challenges: GetProfile, the challenge level / state / recompute / reward code and the
    // definition copy (thresholds +0x40..+0x48, rewards +0x4C..+0x54), the points reward site.
    {F_Challenges, {FN_GetProfile, "53 56 57 8B D9 E8 FA A2 27 00 8B F8 8B CF", "GetProfile(controller)",
                    "53 56 57 8B D9 E8 96 9E 27 00 8B F8 8B CF"}},
    {F_Challenges, {FN_ChLevel, "32 C0 56 8B 74 24 08 0F B6 D0 3B 74 91 40 7C 08 FE C0 3C 03 72 ED B0 03 5E C2", "challenge level from progress"}},
    {F_Challenges, {FN_ChState, "8A 54 24 08 80 FA 03 56 74 55", "challenge state"}},
    {F_Challenges, {FN_ChRecompute, "56 8B F1 FF 76 58 8B 06 FF 90 54 01 00 00 8B 16 8B CE 88 46 30 50 FF 76", "challenge recompute from +0x58"}},
    {F_Challenges, {scc::VA(0, 0x004CD7BF), "8B 51 2C 8B 44 24 04 C1 EA 02 33 10 83 E2 01 31 10 F6 41 2C 04 74 2E 8A 51 33 80 FA 01 53 75 10 8A 59 30 84 DB 76 09 0F B6 D3 8B 54 91 48", "challenge reward"}},
    {F_Challenges, {scc::VA(0, 0x004CD6E4), "8B 44 24 10 8B 08 89 4E 40 8B 48 04 89 4E 44 8B 48 18 89 4E 48 8B 48 08 89 4E 4C 8B 48 0C 89 4E 50 8B 48 10 89 4E 54", "challenge definition: thresholds, rewards"}},
    {F_Challenges, {scc::VA(0x004ED331, 0x004ED710), "8B 45 F0 01 43 60 01 43 5C", "challenge reward: +0x60 / +0x5C"}},
    {F_Challenges, {FN_Return0, "33 C0 C3", "return 0"}},
    {F_Challenges, {FN_Return1, "33 C0 40 C3", "return 1"}},
};
bool g_feat[F_Count];

// ---------------------------------------------------------------------------------------------
// Code patches (Undetectable / FreeUpgrades): written with WriteCodeAtomic, restored when off
// ---------------------------------------------------------------------------------------------
struct CodePatch {
    DWORD va;
    BYTE n;
    BYTE orig[6];
    BYTE repl[6];
    const char* what;
    bool on;
    bool bad;  // bytes were neither ours nor vanilla: left alone
};
// The bytes are the same on both builds (the vision jng / jmp both land at the loop end: retail
// 0x697CFF, Ubisoft Connect 0x697F99).
CodePatch g_patchVision = {scc::VA(0x00697433, 0x006976CD), 6, {0x0F, 0x8E, 0xC6, 0x08, 0x00, 0x00},
                           {0xE9, 0xC7, 0x08, 0x00, 0x00, 0x90}, "vision loop (jng -> jmp to the loop end)", false, false};
CodePatch g_patchDetect = {scc::VA(0x006BA9EE, 0x006BAE8E), 2, {0x75, 0x65}, {0xEB, 0x65}, "first detection (jne -> jmp)",
                           false, false};
CodePatch g_patchPrice = {scc::VA(0x0077B95D, 0x0077BDE7), 2, {0x75, 0x06}, {0xEB, 0x06}, "upgrade price (jne -> jmp)",
                          false, false};

// scc::InstallLevelGen() only knows the retail site. Same hook on either build: LoadMap's call
// 0x7A186A -> 0x795364 (retail) / 0x7A1D92 -> 0x7955A6 (Ubisoft Connect), same shared counter and stub.
bool InstallLevelGenAnyBuild() {
    if (scc::GameBuild() == scc::BUILD_RETAIL) return scc::InstallLevelGen();
    DWORD site = scc::VA(0x007A186A, 0x007A1D92), orig = scc::VA(0x00795364, 0x007955A6);
    scc::LevelShared* s = scc::LevelBlock();
    if (!s || !site) return false;
    if (s->hooked) return true;
    scc::PatchLock lock;
    if (s->hooked) return true;
    int r = scc::ChainCall5(site, orig, reinterpret_cast<void*>(&scc::LevelLoadStub), &scc::g_levelNext);
    if (r > 0) s->hooked = 1;
    return r > 0;
}

bool Same(DWORD va, const BYTE* b, size_t n) {
    __try {
        return memcmp(reinterpret_cast<const void*>(va), b, n) == 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

void SetPatch(CodePatch& p, bool want) {
    if (p.on == want || p.bad) return;
    const BYTE* from = want ? p.orig : p.repl;
    const BYTE* to = want ? p.repl : p.orig;
    if (!Same(p.va, from, p.n)) {
        p.bad = true;
        Log("Patch %08lX (%s): unexpected bytes, left alone", p.va, p.what);
        return;
    }
    if (!WriteCodeAtomic(p.va, to, p.n)) {
        p.bad = true;
        Log("Patch %08lX (%s): write failed", p.va, p.what);
        return;
    }
    p.on = want;
    Log("Patch %08lX %s: %s", p.va, want ? "on" : "off", p.what);
}

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
// Toggles (key + state). God / Invisible: [Cheats] only sets the state at start. The others: [Cheats]
// is the live state (a changed value applies on ConvictionReload).
enum Tog { T_God, T_Invisible, T_Ammo, T_NoReload, T_Execute, T_Gadgets, T_Undetectable, T_FreeUpgrades, T_Count };
const char* const kTogKey[T_Count] = {"God", "Invisible", "UnlimitedAmmo", "NoReload",
                                      "ExecuteReady", "UnlimitedGadgets", "Undetectable", "FreeUpgrades"};
const char* const kTogDefKey[T_Count] = {"F10", "F12", "None", "None", "None", "None", "None", "None"};
const Feat kTogFeat[T_Count] = {F_Count, F_Count, F_Ammo, F_Ammo, F_Execute, F_Gadgets, F_Undetectable, F_FreeUpgrades};
enum Act { A_Emp, A_Points, A_Count };
const char* const kActKey[A_Count] = {"PortableEMP", "AddPoints"};
const char* const kActDefKey[A_Count] = {"F4", "None"};

struct Config {
    int keyTog[T_Count] = {};
    int keyAct[A_Count] = {};
    int modifier = 0;
    bool tog[T_Count] = {};  // [Cheats] values
    int addPoints = 1000;
    bool unlockAll = false;
    bool completeChallenges = false;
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
    for (int i = 0; i < T_Count; ++i) {
        g_cfg.keyTog[i] = key(kTogKey[i], kTogDefKey[i]);
        g_cfg.tog[i] = GetPrivateProfileIntA("Cheats", kTogKey[i], 0, ini) != 0;
    }
    for (int i = 0; i < A_Count; ++i) g_cfg.keyAct[i] = key(kActKey[i], kActDefKey[i]);
    g_cfg.modifier = key("Modifier", "None");
    int pts = GetPrivateProfileIntA("Cheats", "AddPointsAmount", 1000, ini);
    g_cfg.addPoints = pts < 1 ? 1 : pts > 100000 ? 100000 : pts;
    g_cfg.unlockAll = GetPrivateProfileIntA("Cheats", "UnlockAll", 0, ini) != 0;
    g_cfg.completeChallenges = GetPrivateProfileIntA("Cheats", "CompleteChallenges", 0, ini) != 0;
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
using VoidFn = void(__fastcall*)(BYTE* self, void*);
using BoolArgFn = void(__fastcall*)(BYTE* self, void*, int on);  // thiscall, one stack arg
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

// A pointer that can be an object in the game heap with a vtable in the exe.
bool LooksLikeObject(BYTE* p) {
    DWORD a = reinterpret_cast<DWORD>(p);
    if (a < 0x10000 || (a & 3)) return false;
    DWORD vt = U32(p, 0);
    return vt >= 0x00F00000 && vt < 0x01400000;
}

// ---------------------------------------------------------------------------------------------
// Cheat state (game thread only)
// ---------------------------------------------------------------------------------------------
bool g_on[T_Count] = {};
bool g_prevTog[T_Count] = {};
bool g_prevAct[A_Count] = {};
bool g_pendingAct[A_Count] = {};
bool g_warnedNet = false;

// The pawn the flags were applied to, and which bits the plugin set itself (only those are cleared).
BYTE* g_pawn = nullptr;
DWORD g_pawnVtable = 0;  // its vtable, to tell it is still that pawn
DWORD g_pawnGen = 0;  // scc::LevelGen() when it was taken
bool g_setGod = false;
bool g_setInvisible = false;
float g_maxHealth = 0.f;
float g_lastTime = -1.f;  // LevelInfo TimeSeconds of the previous tick

// Mark manager the execute flag was set on.
BYTE* g_mm = nullptr;
DWORD g_mmGen = 0;
bool g_setExec = false;

// Guns the ammo bits were set on. Kept until the bits are cleared again.
struct Gun {
    BYTE* w;
    DWORD vt;
    bool unl;  // we set +0x854 & 0x40
    bool mag;  // we set +0x85C & 0x200
};
Gun g_guns[8];
int g_nGuns = 0;

// Unlimited gadgets: count seen on the previous tick, when a drop was seen, last refill.
int g_gadgetPrev = -1;
DWORD g_gadgetDropAt = 0;
DWORD g_lastRefill = 0;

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
void ApplyFlag(BYTE* obj, DWORD off, DWORD bit, bool want, bool& setByUs, const char* what) {
    DWORD& v = U32(obj, off);
    bool has = (v & bit) != 0;
    if (want && !has) {
        v |= bit;
        setByUs = true;
        Log("%s on (%p)", what, obj);
    } else if (!want && has && setByUs) {
        v &= ~bit;
        setByUs = false;
        Log("%s off (%p)", what, obj);
    } else if (!want && setByUs) {
        setByUs = false;  // someone else cleared it
    }
}

// The player's inventory (back pointer +0x2C == pawn), or null.
BYTE* Inventory(BYTE* pawn) {
    BYTE* inv = PTR(pawn, PAWN_Inventory);
    DWORD a = reinterpret_cast<DWORD>(inv);
    if (a < 0x10000 || (a & 3) || PTR(inv, INV_Pawn) != pawn) return nullptr;
    return inv;
}

// Clears bits the plugin set on a remembered gun, if it is still the same object.
void RestoreGun(Gun& g, bool unl, bool mag) {
    unl &= g.unl;
    mag &= g.mag;
    __try {
        if (U32(g.w, 0) == g.vt) {
            if (unl) U32(g.w, WPN_Flags854) &= ~BIT_Unlimited;
            if (mag) U32(g.w, WPN_Flags85C) &= ~BIT_NoMagUse;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    if (unl) g.unl = false;
    if (mag) g.mag = false;
}

void CompactGuns() {
    int n = 0;
    for (int i = 0; i < g_nGuns; ++i)
        if (g_guns[i].unl || g_guns[i].mag) g_guns[n++] = g_guns[i];
    g_nGuns = n;
}

// Sets / clears the ammo bits on one carried gun.
void ApplyGun(BYTE* pawn, BYTE* w, bool unl, bool mag) {
    if (!w || !LooksLikeObject(w) || PTR(w, WPN_Owner) != pawn) return;
    Gun* g = nullptr;
    for (int i = 0; i < g_nGuns; ++i)
        if (g_guns[i].w == w) g = &g_guns[i];
    DWORD& f854 = U32(w, WPN_Flags854);
    DWORD& f85C = U32(w, WPN_Flags85C);
    bool needUnl = unl && !(f854 & BIT_Unlimited);
    bool needMag = mag && !(f85C & BIT_NoMagUse);
    if (!g) {
        if (!needUnl && !needMag) return;
        if (g_nGuns == (int)(sizeof(g_guns) / sizeof(g_guns[0]))) {
            RestoreGun(g_guns[0], true, true);  // oldest: a gun dropped long ago
            CompactGuns();
        }
        g = &g_guns[g_nGuns++];
        *g = {w, U32(w, 0), false, false};
    }
    if (needUnl) {
        f854 |= BIT_Unlimited;
        g->unl = true;
        Log("Unlimited ammo on gun %p (%s)", w, ClassName(w) ? ClassName(w) : "?");
    } else if (!unl && g->unl) {
        f854 &= ~BIT_Unlimited;
        g->unl = false;
        Log("Unlimited ammo off gun %p", w);
    }
    if (needMag) {
        f85C |= BIT_NoMagUse;
        g->mag = true;
        Log("No reload on gun %p (%s)", w, ClassName(w) ? ClassName(w) : "?");
    } else if (!mag && g->mag) {
        f85C &= ~BIT_NoMagUse;
        g->mag = false;
        Log("No reload off gun %p", w);
    }
}

void ApplyAmmo(BYTE* pawn, bool unl, bool mag) {
    if (!unl || !mag) {
        // Every remembered gun, carried or not (dropped, swapped), loses the bits of a cheat that is off.
        for (int i = 0; i < g_nGuns; ++i) RestoreGun(g_guns[i], !unl, !mag);
        CompactGuns();
    }
    if (!pawn || (!unl && !mag)) return;
    BYTE* held = PTR(pawn, PAWN_Weapon);
    if (BYTE* inv = Inventory(pawn)) {
        ApplyGun(pawn, PTR(inv, INV_Gun1), unl, mag);
        ApplyGun(pawn, PTR(inv, INV_Gun2), unl, mag);
    }
    ApplyGun(pawn, held, unl, mag);
}

// First item of the gadget stack of a type, or null.
BYTE* GadgetItem(BYTE* inv, BYTE type) {
    int n = (int)U32(inv, INV_NumStacks);
    BYTE** stacks = reinterpret_cast<BYTE**>(PTR(inv, INV_Stacks));
    if (n <= 0 || n > 64 || !stacks) return nullptr;
    for (int i = 0; i < n; ++i) {
        BYTE* s = stacks[i];
        if (!s || *(s + STACK_Type) != type) continue;
        BYTE** items = reinterpret_cast<BYTE**>(PTR(s, STACK_Items));
        if ((int)U32(s, STACK_Count) <= 0 || !items) return nullptr;
        BYTE* item = items[0];
        return item && LooksLikeObject(item) ? item : nullptr;
    }
    return nullptr;
}

// Gadgets carried (all stacks) plus portable EMP charges; -1 if unknown.
int GadgetTotal(BYTE* inv) {
    int n = (int)U32(inv, INV_NumStacks);
    BYTE** stacks = reinterpret_cast<BYTE**>(PTR(inv, INV_Stacks));
    if (n < 0 || n > 64 || (n && !stacks)) return -1;
    int total = 0;
    for (int i = 0; i < n; ++i) {
        BYTE* s = stacks[i];
        if (!s) continue;
        int c = (int)U32(s, STACK_Count);
        if (c > 0 && c < 1000) total += c;
    }
    if (BYTE* emp = GadgetItem(inv, GADGET_PortableEMP)) {
        int c = (int)U32(emp, EMP_Charges);
        if (c > 0 && c < 1000) total += c;
    }
    return total;
}

// Unlimited gadgets: a drop in the count is refilled by the game's weapon stash refill (spawns the
// missing loadout gadgets into the inventory and resets the portable EMP's charges). Waits 0.75 s so a
// throw finishes first; at most once a second.
void ApplyGadgets(BYTE* pawn, bool running) {
    BYTE* inv = Inventory(pawn);
    if (!inv) return;
    int total = GadgetTotal(inv);
    if (total < 0) return;
    DWORD now = GetTickCount();
    if (g_gadgetPrev >= 0 && total < g_gadgetPrev && !g_gadgetDropAt) g_gadgetDropAt = now ? now : 1;
    g_gadgetPrev = total;
    if (!g_gadgetDropAt || !running) return;
    if (now - g_gadgetDropAt < 750 || now - g_lastRefill < 1000) return;
    g_gadgetDropAt = 0;
    g_lastRefill = now;
    reinterpret_cast<VoidFn>(FN_RefillGadgets)(inv, nullptr);
    int after = GadgetTotal(inv);
    Log("Gadgets refilled: %d -> %d", total, after);
    g_gadgetPrev = after;
}

void UseEmp(BYTE* pawn) {
    BYTE* inv = Inventory(pawn);
    BYTE* item = inv ? GadgetItem(inv, GADGET_PortableEMP) : nullptr;
    if (!item) {
        Log("Portable EMP key: no portable EMP carried");
        return;
    }
    DWORD st = U32(item, EMP_State);
    int charges = (int)U32(item, EMP_Charges);
    if (st & 2) {
        Log("Portable EMP key: already on");
        return;
    }
    if (st & 1) {
        Log("Portable EMP key: malfunctioning (story)");
        return;
    }
    if (charges <= 0) {
        Log("Portable EMP key: no charges left");
        return;
    }
    // SetActive(1) turns it off instead (and uses a charge) when it isn't fully recharged.
    if (F32(item, EMP_Energy) != F32(item, EMP_EnergyMax)) {
        Log("Portable EMP key: recharging");
        return;
    }
    reinterpret_cast<BoolArgFn>(FN_EmpSetActive)(item, nullptr, 1);
    Log("Portable EMP fired (item %p, %d charge(s), state %08lX -> %08lX)", item, charges, st, U32(item, EMP_State));
    Beep2(true);
}

void AddPoints(BYTE* pc) {
    BYTE* prof = reinterpret_cast<PtrFn>(FN_GetProfile)(pc, nullptr);
    if (!prof) {
        Log("Add points key: no profile");
        return;
    }
    int cur = (int)U32(prof, PROF_Points);
    int add = g_cfg.addPoints;
    if (cur < 0 || cur > 99999999 - add) {
        Log("Add points key: points %d, not changed", cur);
        return;
    }
    U32(prof, PROF_Points) += add;
    U32(prof, PROF_Earned) += add;
    Log("P.E.C. points %d -> %d (+%d)", cur, cur + add, add);
    Beep2(true);
}

// ---------------------------------------------------------------------------------------------
// Unlock all / complete challenges: edits of the local profile (the one AddPoints uses). The game
// writes them to its save the next time it saves the profile. Switching them off undoes nothing.
// ---------------------------------------------------------------------------------------------
DWORD g_profLast = 0;        // GetTickCount of the last pass (one every 2 s)
DWORD g_profWarned = 0;      // vtable of a profile / inventory that was not the expected one (logged once)
BYTE* g_paidProf = nullptr;  // challenges paid for on this profile in this run
int g_paidEarned = 0;        // its total earned (+0x60) after the last pass
BYTE* g_paid[512];
int g_nPaid = 0;

inline int& I32(BYTE* p, DWORD off) { return *reinterpret_cast<int*>(p + off); }

void UnlockAll(BYTE* prof) {
    BYTE* inv = PTR(prof, PROF_Inventory);
    if (!LooksLikeObject(inv) || U32(inv, 0) != VT_PecInventory) {
        DWORD vt = LooksLikeObject(inv) ? U32(inv, 0) : 0;
        if (g_profWarned != vt + 1) Log("Unlock all: P.E.C. inventory %p (vtable %08lX) not the expected one; nothing changed", inv, vt);
        g_profWarned = vt + 1;
        return;
    }
    for (const PecList& l : kPecLists) {
        BYTE* data = PTR(inv, l.data);
        int n = I32(inv, l.count);
        if (!data || n <= 0 || n > 4096) continue;
        int changed = 0;
        for (int i = 0; i < n; ++i) {
            BYTE* r = data + i * l.size;
            if (U32(r, l.flags) & 1) continue;
            U32(r, l.flags) |= 1;
            ++changed;
            Log("Unlock all: %s record %d (key %02X %02X) unlocked", l.what, i, r[0], r[1]);
        }
        if (changed) Log("Unlock all: %d of %d %s unlocked", changed, n, l.what);
    }
}

// Level reached at progress p, as the challenge's vtable +0x154 (0x4CD5F7) computes it: 3 = done.
int ChLevel(const int* thr, int p) {
    for (int l = 0; l < 3; ++l)
        if (p < thr[l]) return l;
    return 3;
}

bool Paid(BYTE* c) {
    for (int i = 0; i < g_nPaid; ++i)
        if (g_paid[i] == c) return true;
    return false;
}

void CompleteChallenges(BYTE* prof) {
    // A new profile, or its points changed since the last pass (the save was loaded into it, which
    // also brings back the saved progress, or points were earned): what was paid before no longer
    // counts.
    if (prof != g_paidProf || I32(prof, PROF_Earned) != g_paidEarned) {
        g_paidProf = prof;
        g_nPaid = 0;
    }
    BYTE** arr = reinterpret_cast<BYTE**>(PTR(prof, PROF_Challenges));
    int n = I32(prof, PROF_NumChallenges);
    if (!arr || n <= 0 || n > 1024) return;
    int done = 0, points = 0;
    for (int i = 0; i < n; ++i) {
        BYTE* c = arr[i];
        if (!LooksLikeObject(c)) continue;
        const DWORD* vt = reinterpret_cast<const DWORD*>(U32(c, 0));
        // Only the base challenge code (every UEChallenge* class keeps these slots); achievements and
        // anything else are left alone.
        if (vt[SLOT_ChLevel / 4] != FN_ChLevel || vt[SLOT_ChState / 4] != FN_ChState ||
            vt[SLOT_ChRecompute / 4] != FN_ChRecompute || vt[SLOT_ChIsAchievement / 4] != FN_Return0 ||
            vt[SLOT_ChIsChallenge / 4] != FN_Return1)
            continue;
        int thr[3] = {I32(c, CH_Thr), I32(c, CH_Thr + 4), I32(c, CH_Thr + 8)};
        int prog = I32(c, CH_Progress);
        int top = 0;
        for (int t : thr)
            if (t > top) top = t;
        if (top <= 0 || top > 100000000) continue;
        int level = ChLevel(thr, prog);
        if (level >= 3) continue;
        // Points as the game pays them (0x4CD7BF) when each threshold is reached in turn: a new level
        // 1 or 2 pays reward [level - 1], completing pays reward [stages] (stages 0 or 2).
        int stages = c[CH_Stages] <= 2 ? c[CH_Stages] : 0;
        int pay = 0, cur = level;
        for (int k = 0; k < 3; ++k) {
            if (thr[k] <= prog) continue;
            int l = ChLevel(thr, thr[k]);
            if (l <= cur) continue;
            int r = l >= 3 ? I32(c, CH_Reward + 4 * stages) : I32(c, CH_Reward + 4 * (l - 1));
            if (r > 0 && r <= 1000000) pay += r;
            cur = l;
        }
        I32(c, CH_Progress) = top;
        reinterpret_cast<VoidFn>(vt[SLOT_ChRecompute / 4])(c, nullptr);
        ++done;
        // Paid once per challenge object while the profile's points don't change otherwise, so a
        // challenge the game resets is completed again without paying twice.
        bool again = Paid(c);
        int pts = I32(prof, PROF_Points);
        if (again || pts < 0 || pts > 99999999 - pay) pay = 0;
        if (pay) {
            I32(prof, PROF_Points) += pay;
            I32(prof, PROF_Earned) += pay;
            points += pay;
        }
        if (!again && g_nPaid < (int)(sizeof(g_paid) / sizeof(g_paid[0]))) g_paid[g_nPaid++] = c;
        const char* cls = ClassName(c);
        Log("Challenge %u (%s) completed: progress %d -> %d, level %d -> %d, +%d P.E.C. points%s", c[CH_Id],
            cls ? cls : "?", prog, top, level, (int)c[CH_Level], pay, again ? " (paid before in this run)" : "");
    }
    g_paidEarned = I32(prof, PROF_Earned);
    if (done)
        Log("Complete challenges: %d challenge(s) completed, +%d P.E.C. points (now %d)", done, points,
            I32(prof, PROF_Points));
}

void ProfileCheats(BYTE* pc) {
    DWORD now = GetTickCount();
    if (g_profLast && now - g_profLast < 2000) return;
    g_profLast = now;
    BYTE* prof = reinterpret_cast<PtrFn>(FN_GetProfile)(pc, nullptr);
    if (!prof) return;
    DWORD vt = U32(prof, 0);
    if (vt != VT_ChProfile && vt != VT_ChProfileExt) {
        if (g_profWarned != vt) Log("Profile %p has vtable %08lX, not a challenge profile; nothing changed", prof, vt);
        g_profWarned = vt;
        return;
    }
    if (g_cfg.unlockAll && g_feat[F_Unlock]) {
        __try {
            UnlockAll(prof);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            Log("Unlock all faulted");
        }
    }
    if (g_cfg.completeChallenges && g_feat[F_Challenges]) {
        __try {
            CompleteChallenges(prof);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            Log("Complete challenges faulted");
        }
    }
}

// The player pawn changed within a level: clear the bits this plugin set on the old pawn and on the
// guns it carried, if they are still those objects.
void ForgetPawn() {
    __try {
        if (U32(g_pawn, 0) == g_pawnVtable) {
            if (g_setGod) U32(g_pawn, PAWN_Bools698) &= ~BIT_God;
            if (g_setInvisible) U32(g_pawn, ACTOR_Bools3D4) &= ~BIT_Invisible;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    for (int i = 0; i < g_nGuns; ++i) {
        __try {
            BYTE* owner = PTR(g_guns[i].w, WPN_Owner);
            if (owner == g_pawn || !owner) RestoreGun(g_guns[i], true, true);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    g_nGuns = 0;
    Log("Player pawn %p left: cheat flags taken off it", g_pawn);
}

bool Want(Tog t, bool allowed) {
    return allowed && g_on[t] && (kTogFeat[t] == F_Count || g_feat[kTogFeat[t]]);
}

void Apply(BYTE* eng) {
    bool net = Networked();
    bool allowed = !net;
    bool any = false;
    for (int i = 0; i < T_Count; ++i) any |= g_on[i];
    if (net && any && !g_warnedNet) {
        g_warnedNet = true;
        Log("Networked session: cheats are not applied (they would desync the session)");
    }
    if (!net) g_warnedNet = false;

    // Code patches don't depend on the pawn (restored as soon as a session is networked).
    if (g_feat[F_Undetectable]) {
        bool u = Want(T_Undetectable, allowed);
        SetPatch(g_patchVision, u);
        SetPatch(g_patchDetect, u);
    }
    if (g_feat[F_FreeUpgrades]) SetPatch(g_patchPrice, Want(T_FreeUpgrades, allowed));

    BYTE* pc = nullptr;
    BYTE* pawn = nullptr;
    __try {
        pc = reinterpret_cast<PtrFn>(FN_LocalController)(eng, nullptr);
        pawn = pc ? PTR(pc, PC_Pawn) : nullptr;
        if (pawn && !(U32(pawn, ACTOR_Flags64) & 0x100000)) pawn = nullptr;  // not a player pawn
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        pawn = nullptr;
    }
    // Profile edits need only the controller (they also run in the menus).
    if (allowed && pc && ((g_cfg.unlockAll && g_feat[F_Unlock]) || (g_cfg.completeChallenges && g_feat[F_Challenges]))) {
        __try {
            ProfileCheats(pc);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            Log("Profile cheats faulted");
        }
    }
    if (!pawn) {
        // No pawn for now (cutscene, menu, loading): keep the state; the same pawn may come back.
        for (bool& a : g_pendingAct) a = false;
        return;
    }
    DWORD gen = scc::LevelGen();
    if (pawn != g_pawn || gen != g_pawnGen) {
        // A new pawn (map load, checkpoint respawn, possession).
        if (g_pawn && pawn != g_pawn && gen == g_pawnGen) ForgetPawn();  // same level: the old pawn may still exist
        else g_nGuns = 0;                              // another level: those objects are gone
        // A save made with a cheat on brings the flag back on the new pawn: still ours.
        bool god = g_setGod, inv = g_setInvisible;
        g_setGod = g_setInvisible = false;
        __try {
            g_setGod = god && (U32(pawn, PAWN_Bools698) & BIT_God);
            g_setInvisible = inv && (U32(pawn, ACTOR_Bools3D4) & BIT_Invisible);
            g_pawnVtable = U32(pawn, 0);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
        g_pawn = pawn;
        g_pawnGen = gen;
        g_maxHealth = 0.f;
        g_lastTime = -1.f;
        g_diagPrimed = false;
        g_gadgetPrev = -1;
        g_gadgetDropAt = 0;
        memset(g_ctrlVt, 0, sizeof(g_ctrlVt));
        memset(g_pawnVt, 0, sizeof(g_pawnVt));
        Log("Player pawn %p (controller %p)", pawn, pc);
    }

    // The game runs (not paused, in a menu or loading) when its clock moved since the last tick.
    bool running = false;
    __try {
        BYTE* level = PTR(pawn, ACTOR_Level);
        float t = level ? F32(level, LEVEL_Time) : -1.f;
        running = g_lastTime >= 0.f && t != g_lastTime;
        g_lastTime = t;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }

    __try {
        ApplyFlag(pawn, PAWN_Bools698, BIT_God, Want(T_God, allowed), g_setGod, "God mode");
        ApplyFlag(pawn, ACTOR_Bools3D4, BIT_Invisible, Want(T_Invisible, allowed), g_setInvisible, "Invisible");

        BYTE* health = PTR(pawn, PAWN_Health);
        if (health) {
            float h = F32(health, HEALTH_Value);
            if (h > g_maxHealth && h < 100000.f) g_maxHealth = h;
            // God mode keeps you alive at 1; refill so the low-health effects don't stay on.
            if (Want(T_God, allowed) && g_cfg.refillHealth && g_maxHealth > 0.f && h > 0.f && h < g_maxHealth)
                F32(health, HEALTH_Value) = g_maxHealth;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }

    if (g_feat[F_Ammo]) {
        __try {
            ApplyAmmo(pawn, Want(T_Ammo, allowed), Want(T_NoReload, allowed));
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }

    if (g_feat[F_Execute]) {
        __try {
            BYTE* mm = PTR(pc, PC_MarkManager);
            if (mm && U32(mm, 0) != VT_MarkManager) mm = nullptr;
            if (mm && (mm != g_mm || gen != g_mmGen)) {
                // Clear the bit on a previous mark manager of this level; carry it if a save brought it back.
                if (g_mm && mm != g_mm && g_setExec && gen == g_mmGen) {
                    __try {
                        if (U32(g_mm, 0) == VT_MarkManager) U32(g_mm, MM_Flags) &= ~BIT_ExecNoTokens;
                    } __except (EXCEPTION_EXECUTE_HANDLER) {
                    }
                }
                g_setExec = g_setExec && (U32(mm, MM_Flags) & BIT_ExecNoTokens);
                g_mm = mm;
                g_mmGen = gen;
            }
            if (mm) ApplyFlag(mm, MM_Flags, BIT_ExecNoTokens, Want(T_Execute, allowed), g_setExec, "Execute ready");
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }

    if (g_feat[F_Gadgets] && Want(T_Gadgets, allowed)) {
        __try {
            ApplyGadgets(pawn, running);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            Log("Gadget refill faulted");
        }
    } else {
        g_gadgetPrev = -1;
        g_gadgetDropAt = 0;
    }

    // Key actions run only while the game runs and outside a networked session.
    if (g_pendingAct[A_Emp] && (!allowed || running)) {
        g_pendingAct[A_Emp] = false;
        if (allowed && g_feat[F_Emp]) {
            __try {
                UseEmp(pawn);
            } __except (EXCEPTION_EXECUTE_HANDLER) {
                Log("Portable EMP key faulted");
            }
        }
    }
    if (g_pendingAct[A_Points] && (!allowed || running)) {
        g_pendingAct[A_Points] = false;
        if (allowed && g_feat[F_Points]) {
            __try {
                AddPoints(pc);
            } __except (EXCEPTION_EXECUTE_HANDLER) {
                Log("Add points key faulted");
            }
        }
    }

    if (g_cfg.diagPose) {
        if (Want(T_Invisible, allowed)) DiagTick(pc, pawn, true);
        else g_diagPrimed = false;
    }
}

void PollKeys() {
    bool fg = GameIsForeground() && !Networked();  // keys do nothing in a networked session
    bool mod = !g_cfg.modifier || (GetAsyncKeyState(g_cfg.modifier) & 0x8000);
    for (int i = 0; i < T_Count; ++i) {
        int k = g_cfg.keyTog[i];
        bool down = fg && k && (GetAsyncKeyState(k) & 0x8000);
        if (down && !g_prevTog[i] && mod) {
            if (kTogFeat[i] != F_Count && !g_feat[kTogFeat[i]]) {
                Log("%s key: not available on this game build", kTogKey[i]);
            } else {
                g_on[i] = !g_on[i];
                Log("%s key: %s", kTogKey[i], g_on[i] ? "ON" : "off");
                Beep2(g_on[i]);
            }
        }
        g_prevTog[i] = down;
    }
    for (int i = 0; i < A_Count; ++i) {
        int k = g_cfg.keyAct[i];
        bool down = fg && k && (GetAsyncKeyState(k) & 0x8000);
        if (down && !g_prevAct[i] && mod) g_pendingAct[i] = true;
        g_prevAct[i] = down;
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
    int build = scc::GameBuild();
    Log("Game build: %s", scc::BuildName(build));
    if (build == scc::BUILD_UNKNOWN) return false;
    bool ok = true;
    for (const Sig& s : kSigs)
        if (!CheckBytes(s.va, SigHex(s))) {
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

    static const char* const kFeatName[F_Count] = {"ammo", "execute", "gadgets", "portable EMP key", "points",
                                                   "free upgrades", "undetectable", "unlock all", "complete challenges"};
    for (int f = 0; f < F_Count; ++f) g_feat[f] = true;
    for (const FeatSig& fs : kFeatSigs)
        if (!fs.s.va) {
            if (g_feat[fs.f]) Log("%s: not mapped on this game build, disabled", kFeatName[fs.f]);
            g_feat[fs.f] = false;
        } else if (!CheckBytes(fs.s.va, SigHex(fs.s))) {
            Log("Signature mismatch at %08lX (%s): %s disabled", fs.s.va, fs.s.what, kFeatName[fs.f]);
            g_feat[fs.f] = false;
        }
    if (g_feat[F_Undetectable] && (!Same(g_patchVision.va, g_patchVision.orig, g_patchVision.n) ||
                                   !Same(g_patchDetect.va, g_patchDetect.orig, g_patchDetect.n))) {
        Log("Undetectable sites already changed by something else: disabled");
        g_feat[F_Undetectable] = false;
    }
    if (g_feat[F_FreeUpgrades] && !Same(g_patchPrice.va, g_patchPrice.orig, g_patchPrice.n)) {
        Log("Upgrade price site already changed by something else: free upgrades disabled");
        g_feat[F_FreeUpgrades] = false;
    }

    g_origTick = reinterpret_cast<TickFn>(tick);
    return PatchSlot(VT_GameEngine, SLOT_Tick, reinterpret_cast<void*>(&Hook_Tick));
}

void LogState(const char* head) {
    char line[512];
    int n = snprintf(line, sizeof(line), "%s:", head);
    for (int i = 0; i < T_Count && n < (int)sizeof(line); ++i)
        n += snprintf(line + n, sizeof(line) - n, " %s=%d(key 0x%X)", kTogKey[i], g_on[i], g_cfg.keyTog[i]);
    for (int i = 0; i < A_Count && n < (int)sizeof(line); ++i)
        n += snprintf(line + n, sizeof(line) - n, " %s key 0x%X", kActKey[i], g_cfg.keyAct[i]);
    Log("%s", line);
    Log("  Modifier=0x%X AddPointsAmount=%d UnlockAll=%d CompleteChallenges=%d RefillHealth=%d Diagnostics.Pose=%d",
        g_cfg.modifier, g_cfg.addPoints, g_cfg.unlockAll, g_cfg.completeChallenges, g_cfg.refillHealth, g_cfg.diagPose);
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
    for (int i = 0; i < T_Count; ++i) g_on[i] = g_cfg.tog[i];
    LogState("ConvictionCheats 2 loaded");
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    if (!InstallLevelGenAnyBuild()) Log("Map load counter not hooked; a new map is only seen as a new pawn");
    Log("Hooks installed");
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// Keys, amounts, UnlockAll, CompleteChallenges, RefillHealth and Beep apply at once. [Cheats] God / Invisible only set the state the
// cheats start in (next game start). The other [Cheats] switches apply when their value changed, so a
// reload doesn't undo what the keys switched. They are marked local in the INI, so a co-op host's values
// never reach this PC through Conviction.Sync.
// A key rebound while the new one is held down doesn't fire until it is pressed again.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_dir[0]) return 1;
    bool old[T_Count];
    memcpy(old, g_cfg.tog, sizeof(old));
    Config was = g_cfg;
    LoadConfig();
    for (int i = T_Ammo; i < T_Count; ++i)
        if (g_cfg.tog[i] != old[i]) g_on[i] = g_cfg.tog[i];
    bool fg = GameIsForeground() && !Networked();
    for (int i = 0; i < T_Count; ++i)
        if (g_cfg.keyTog[i] != was.keyTog[i]) g_prevTog[i] = fg && g_cfg.keyTog[i] && (GetAsyncKeyState(g_cfg.keyTog[i]) & 0x8000);
    for (int i = 0; i < A_Count; ++i)
        if (g_cfg.keyAct[i] != was.keyAct[i]) g_prevAct[i] = fg && g_cfg.keyAct[i] && (GetAsyncKeyState(g_cfg.keyAct[i]) & 0x8000);
    LogState("Settings reloaded (Conviction.Sync)");
    return 1;
}
