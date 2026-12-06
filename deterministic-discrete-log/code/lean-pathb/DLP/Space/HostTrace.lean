/-
The host run proof follows eth’s CountKSat/Host.lean.
Upstream copyright (c) 2026 Anthropic, PBC.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CountKSat.Interfaces
public import ToTuring.Machine.Host
import all CountKSat.Host
import DLP.Space.FragSpace

public section

namespace DLP.Space

open Groundwork Groundwork.TM Groundwork.Host Turing

private theorem cells_withIO (W : List Bool) (M A B N : List Sym) :
    stackCells (withIO W (st M A B N)) = W.length + M.length + A.length + B.length + N.length := by
  have hu : (Finset.univ : Finset (Option Stk)) =
      {none, some .main, some .a, some .b, some .cnt} := by
    ext k
    rcases k with _ | k
    · simp
    · cases k <;> simp
  simp [stackCells, hu, st, withIO, Finset.sum_insert, Nat.add_assoc]

section HostLoop

variable {M : Stepped (List Bool) (List Bool)} [Enc M.σ]
  {Ps Po : Fr} {tS tO : ℕ → ℕ}
  (hS : ∀ (s : M.σ) (M' A B N : List Sym),
    Ps.Within (st (wd s ++ M') A B N) (tS (len s)) (st (wd (M.step s) ++ M') A B N))
  (hO : ∀ (s : M.σ) (M' A B N : List Sym),
    Po.Within (st (wd s ++ M') A B N) (tO (len s)) (st (wd (M.out s) ++ M') A B N))
  (lO : ∀ (s : M.σ), len (M.out s) ≤ tO (len s))

open CountKSat.HostW in
include hS hO lO in
/-- Each iteration starts with the bounded source-state encoding and its bounded output
encoding. The body uses the stacks cleared by the previous iteration. -/
private theorem mainLoop_space_within (mS : Monotone tS) (mO : Monotone tO) {S L : ℕ}
    (hL : ∀ s : M.σ, size s ≤ S → len s ≤ L) {w : List Bool}
    {s : M.σ} {t : ℕ} (h : M.Reaches S w s t) :
    ∃ s' : M.σ, size s' ≤ S ∧ M.out s' = some w ∧
      WithinCells (CountKSat.HostW.mainLoop Ps Po)
        (withIO [] (st (wd (M.out s) ++ (wd s ++ [])) [] [] []))
        (t * (1 + (tS L + (3 * L + 3 + tO L))) + 1)
        (L + tO L + 3 + fragPushes (body Ps Po) * (tS L + (3 * L + 3 + tO L)))
        (withIO [] (st (wd w ++ (.L :: .R :: .R :: (wd s' ++ []))) [] [] [])) := by
  have head_cells (s : M.σ) (hs : size s ≤ S) :
      stackCells (withIO [] (st (wd (M.out s) ++ (wd s ++ [])) [] [] [])) ≤ L + tO L := by
    have hs' := hL s hs
    have ho' := (lO s).trans (mO hs')
    simp only [cells_withIO, List.length_nil, List.length_append, Nat.zero_add, Nat.add_zero]
    change len (M.out s) + len s ≤ L + tO L
    omega
  induction h with
  | @halt s t ho hs =>
    have hin := head_cells s hs
    have hout := (lO s).trans (mO (hL s hs))
    rw [ho, len_some] at hout
    rw [ho] at hin
    refine ⟨s, hs, ho, ?_⟩
    rw [ho]
    refine (WithinCells.loop_exit (P := body Ps Po) (chkW_some _ _ _ _ _ w)
      (by omega) ?_).mono (by omega) le_rfl
    simp only [cells_withIO, List.length_nil, List.length_append, List.length_cons,
      Nat.zero_add, Nat.add_zero]
    change len w + (len s + 1 + 1 + 1) ≤ _
    have := hL s hs
    omega
  | @step s t ho hs hr ih =>
    obtain ⟨s', hs', ho', hrest⟩ := ih
    have hin := head_cells s hs
    rw [ho] at hin
    have hs₁ := hL s hs
    have hs₂ := hL _ (size_le_of_reaches hr)
    have hstart : stackCells (withIO [] (st (wd s ++ []) [] [] [])) ≤ L := by
      simpa only [cells_withIO, List.length_nil, List.length_append, Nat.add_zero, Nat.zero_add]
        using (show (wd s).length ≤ L from hs₁)
    have hbody : (body Ps Po).Within
        (withIO [] (st (wd s ++ []) [] [] []))
        (tS L + (3 * L + 3 + tO L))
        (withIO [] (st (wd (M.out (M.step s)) ++ (wd (M.step s) ++ [])) [] [] [])) :=
      within_io (((hS s [] [] [] []).mono (mS hs₁)).seq
        ((look_within hO (M.step s) [] [] [] []).mono
          (Nat.add_le_add (by omega) (mO hs₂)))) []
    refine ⟨s', hs', ho', ?_⟩
    rw [ho]
    have hbody' := WithinCells.of_within hbody
      (B := L + tO L + 3 + fragPushes (body Ps Po) * (tS L + (3 * L + 3 + tO L))) (by omega)
    refine (WithinCells.loop_iter (chkW_none _ _ _ _ _) (by omega) (by omega) hbody' hrest).mono
      ?_ le_rfl
    rw [Nat.succ_mul t (1 + (tS L + (3 * L + 3 + tO L)))]
    omega

end HostLoop

/-- The word-output host preserves the stepped run's time bound up to polynomial overhead.
All configurations of the same compiled machine fit a polynomial in input length and stepped
room. The machine and both polynomial exponents are fixed before the input and the run. -/
theorem hostCertificate (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (N : TM2ComputableAux Bool Bool) (q p : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x w : List Bool) (T S : ℕ), M.Runs x T S w →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some (w.map N.outputAlphabet.invFun)) (q * (T + 1) * (x.length + S + 1) ^ q)) ∧
        (letI := N.tm.kFin
         ∀ cfg : N.tm.Cfg,
           StateTransition.Reaches N.tm.step (initList N.tm (x.map N.inputAlphabet.invFun)) cfg →
             (∑ k : N.tm.K, (cfg.stk k).length) ≤ p * (x.length + S + 1) ^ p) := by
  obtain ⟨Pi, tI, pI, mI, hI, -⟩ := (IsPolyT.init (M := M)).elim
  obtain ⟨Ps, tS, pS, mS, hS, -⟩ := (IsPolyT.step (M := M)).elim
  obtain ⟨Po, tO, pO, mO, hO, lO⟩ := (IsPolyT.out (M := M)).elim
  let setup := (Pi.seq (look Po)).io
  let cleanup := dropF.io
  let pushes := fragPushes prologue + fragPushes setup + fragPushes (body Ps Po) +
    fragPushes CountKSat.HostW.epilogue + fragPushes cleanup
  let stateLength (m : ℕ) := 7 * m
  let inputLength (m : ℕ) := 3 * m + 2
  let lookTime (m : ℕ) := 3 * stateLength m + 3 + tO (stateLength m)
  let setupTime (m : ℕ) := tI (inputLength m) + lookTime m
  let epilogueTime (m : ℕ) := 4 * tO (stateLength m) + 3
  let cleanupTime (m : ℕ) := stateLength m + 1
  let roundTime (m : ℕ) := 1 + (tS (stateLength m) + lookTime m)
  let phaseTime (m : ℕ) :=
    4 * m + 3 + setupTime m + 1 + epilogueTime m + cleanupTime m + roundTime m
  let entryCells (m : ℕ) := m + inputLength m + stateLength m + tO (stateLength m) + 3
  have pL : PB stateLength := (PB.const 7).mul PB.id'
  have pInput : PB inputLength := ((PB.const 3).mul PB.id').add (PB.const 2)
  have pOut : PB (fun m => tO (stateLength m)) := pO.comp pL
  have pLook : PB lookTime := (((PB.const 3).mul pL).add (PB.const 3)).add pOut
  have pEpilogue : PB epilogueTime := ((PB.const 4).mul pOut).add (PB.const 3)
  have pRound : PB roundTime := (PB.const 1).add ((pS.comp pL).add pLook)
  have pPhase : PB phaseTime :=
    (((((((PB.const 4).mul PB.id').add (PB.const 3)).add ((pI.comp pInput).add pLook)).add
      (PB.const 1)).add pEpilogue).add (pL.add (PB.const 1))).add pRound
  have pEntry : PB entryCells :=
    (((PB.id'.add pInput).add pL).add pOut).add (PB.const 3)
  obtain ⟨p, hp⟩ := pEntry.add ((PB.const pushes).mul pPhase)
  obtain ⟨q, hq⟩ := pPhase
  let H := CountKSat.HostW.prog Pi Ps Po
  refine ⟨⟨tmOf H, Equiv.refl _, Equiv.refl _⟩, q, p, ?_, ?_⟩
  · intro k
    rcases k with _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  intro x w T S hr
  let m := x.length + S
  let L := stateLength m
  let cap := entryCells m + pushes * phaseTime m
  have hL (s : M.σ) (hs : size s ≤ S) : len s ≤ L := by
    have h := Carried.le s
    dsimp [L, stateLength, m]
    omega
  obtain ⟨s', hs', ho', hLoop⟩ := mainLoop_space_within hS hO lO mS mO hL hr
  have hLast := hL s' hs'
  have hInit := hL _ (CountKSat.HostW.size_le_of_reaches hr)
  have hOut := (lO s').trans (mO hLast)
  rw [ho', len_some] at hOut
  have hw : w.length ≤ tO L := by
    rw [len_bools] at hOut
    omega

  have cap_le {a c u : ℕ} (ha : a ≤ entryCells m) (hu : u ≤ phaseTime m) (hc : c ≤ pushes) :
      a + c * u ≤ cap := Nat.add_le_add ha (Nat.mul_le_mul hc hu)

  have hPrologue := prologue_within x
  have hPrologue' := WithinCells.of_within hPrologue (B := cap) (by
    have hTime : 4 * x.length + 3 ≤ phaseTime m := by dsimp [phaseTime, m]; omega
    have hPush : fragPushes prologue ≤ pushes := by dsimp [pushes]; omega
    refine cap_le ?_ hTime hPush
    simp only [cells_withIO, List.length_nil, Nat.add_zero]
    dsimp [entryCells, m]
    omega)

  have hSetup := within_io ((hI x [] [] [] []).seq
    (CountKSat.HostW.look_within hO (M.init x) [] [] [] [])) []
  rw [List.append_nil] at hSetup
  have hSetupTime : tI (len x) + (3 * len (M.init x) + 3 + tO (len (M.init x))) ≤ setupTime m := by
    have hi := mI (show len x ≤ inputLength m by rw [len_bools]; dsimp [inputLength, m]; omega)
    have ho := mO hInit
    dsimp [setupTime, lookTime]
    change len (M.init x) ≤ stateLength m at hInit
    change tO (len (M.init x)) ≤ tO (stateLength m) at ho
    omega
  change setup.Within _ _ _ at hSetup
  have hSetup' := WithinCells.of_within (hSetup.mono hSetupTime) (B := cap) (by
    have hTime : setupTime m ≤ phaseTime m := by dsimp [phaseTime]; omega
    have hPush : fragPushes setup ≤ pushes := by dsimp [pushes]; omega
    refine cap_le ?_ hTime hPush
    simp only [cells_withIO, List.length_nil, Nat.zero_add, Nat.add_zero]
    change len x ≤ entryCells m
    rw [len_bools]
    dsimp [entryCells, inputLength, m]
    omega)

  have hLoop' := hLoop.mono le_rfl (show _ ≤ cap by
    have hTime : tS L + (3 * L + 3 + tO L) ≤ phaseTime m := by
      dsimp [phaseTime, roundTime, lookTime, L]
      omega
    have hPush : fragPushes (body Ps Po) ≤ pushes := by dsimp [pushes]; omega
    exact cap_le (by dsimp [entryCells, L]; omega) hTime hPush)

  have hEpilogue := (CountKSat.HostW.epilogue_within w (wd s' ++ []) [] []).mono
    (show 4 * w.length + 3 ≤ epilogueTime m by dsimp [epilogueTime, L] at hw ⊢; omega)
  have hEpilogue' := WithinCells.of_within hEpilogue (B := cap) (by
    have hTime : epilogueTime m ≤ phaseTime m := by dsimp [phaseTime]; omega
    have hPush : fragPushes CountKSat.HostW.epilogue ≤ pushes := by dsimp [pushes]; omega
    refine cap_le ?_ hTime hPush
    simp only [cells_withIO, List.length_nil, List.length_append, List.length_cons,
      Nat.zero_add, Nat.add_zero]
    change len w + (len s' + 1 + 1 + 1) ≤ entryCells m
    dsimp [entryCells, L] at hOut hLast ⊢
    omega)

  have hCleanup : cleanup.Within (withIO w (st (wd s' ++ []) [] [] []))
      (cleanupTime m) (withIO w (st [] [] [] [])) := by
    exact (within_io (dropF_within (Enc.toV s') [] [] [] []) w).mono (Nat.add_le_add_right hLast 1)
  have hCleanup' := WithinCells.of_within hCleanup (B := cap) (by
    have hTime : cleanupTime m ≤ phaseTime m := by dsimp [phaseTime]; omega
    have hPush : fragPushes cleanup ≤ pushes := by dsimp [pushes]; omega
    refine cap_le ?_ hTime hPush
    simp only [cells_withIO, List.length_nil, List.length_append, Nat.add_zero]
    change w.length + len s' ≤ entryCells m
    dsimp [entryCells, L] at hw hLast ⊢
    omega)

  have hRun := (((hPrologue'.seq hSetup').seq hLoop').seq hEpilogue').seq hCleanup'
  refine ⟨?_, ?_⟩
  · apply outputs_of_within (H := H) (hRun.within.mono ?_) (List.map_id x) (List.map_id w)
    change 4 * x.length + 3 + setupTime m + (T * roundTime m + 1) +
      epilogueTime m + cleanupTime m ≤ q * (T + 1) * (m + 1) ^ q
    have hRound : roundTime m ≤ phaseTime m := by dsimp [phaseTime]; omega
    have hRounds := Nat.mul_le_mul_left T hRound
    have hPhases := Nat.mul_le_mul_left (T + 1) (hq m)
    have hSum : 4 * x.length + 3 + setupTime m + (T * roundTime m + 1) +
        epilogueTime m + cleanupTime m ≤ (T + 1) * phaseTime m := by
      rw [Nat.succ_mul T (phaseTime m)]
      dsimp [phaseTime, m] at hRounds ⊢
      omega
    simpa only [mul_comm q (T + 1), mul_assoc] using hSum.trans hPhases
  · intro cfg hc
    have hStart : initList (tmOf H) (x.map id) =
        ⟨some H.entry, none, withIO x (st [] [] [] [])⟩ :=
      (congrArg (fun z : List Bool => initList (tmOf H) z) (List.map_id x)).trans (initList_tmOf H x)
    have hc' : StateTransition.Reaches (TM2.step H.m)
        ⟨some H.entry, none, withIO x (st [] [] [] [])⟩ cfg := hStart ▸ hc
    obtain ⟨_, _, hTrace⟩ := hRun
    exact (hTrace.all_reachable (by rfl) hc').trans (hp m)

end DLP.Space
