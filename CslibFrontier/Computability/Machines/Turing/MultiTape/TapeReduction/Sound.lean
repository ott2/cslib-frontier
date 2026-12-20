/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Config

/-!
# Soundness of the two-tape simulator

Every configuration that `TapeReduction.simulator ntm` reaches satisfies an invariant
(`TapeReduction.SimInv`):
* the transcript tape holds a transcript whose control checks;
* the input head and the output are those of the configuration of `ntm` that the transcript
  reaches;
* the phase records how far verification has got (`TapeReduction.PhaseInv`).

The invariant holds initially and is kept by every step of the simulator, whatever it guesses. A
halted configuration has verified every work tape, so its transcript is a run of `ntm` that ends
halted, with the same output (`TapeReduction.exists_halted_of_simulator`).
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-- The projection of a transcript to work tape `i`. -/
abbrev tapeOps (es : List (Entry k Γ Λ)) (i : Fin k) : List (TapeOp Γ) := es.map (·.tapeOp i)

/-- A blank tape with its head at the origin. -/
abbrev blank0 : (ℤ → Option Γ) × ℤ := (fun _ => none, 0)

/-- How far verification has got, by phase: the transcript is complete outside the guess phase,
the tapes before the current one replay, and the scratch tape holds the replay or undo so far. -/
def PhaseInv (ntm : MultiTapeNTM k Γ Λ) (input : List Γ) :
    Option (Phase k Λ) → List (Entry k Γ Λ) → ℤ → (ℤ → Option (Sym k Γ Λ)) → ℤ → Prop
  | some (.guess q), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = some q ∧ tp = es.length ∧
      Z = liftTape (fun _ => none) ∧ zp = 0
  | some .rewind, es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = none ∧ -1 ≤ tp ∧ tp < es.length ∧
      Z = liftTape (fun _ => none) ∧ zp = 0
  | some (.fwd i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = none ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      ∃ j : ℕ, j ≤ es.length ∧ tp = j ∧ Replays (fun _ => none) 0 ((tapeOps es i).take j) ∧
        Z = liftTape (replay ((tapeOps es i).take j) blank0).1 ∧
        zp = (replay ((tapeOps es i).take j) blank0).2
  | some (.undoMove i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = none ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      Replays (fun _ => none) 0 (tapeOps es i) ∧
      ∃ n : ℕ, n ≤ es.length ∧ tp = (n : ℤ) - 1 ∧
        Z = liftTape (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).1 ∧
        zp = (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).2
  | some (.undoWrite i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = none ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      Replays (fun _ => none) 0 (tapeOps es i) ∧
      ∃ (n : ℕ) (hn : n < es.length), tp = n ∧
        Z = liftTape (undo ((tapeOps es i).drop (n + 1)) (replay (tapeOps es i) blank0)).1 ∧
        zp = (undo ((tapeOps es i).drop (n + 1)) (replay (tapeOps es i) blank0)).2 -
          ((es[n].action.workTapes i).2 : ℤ)
  | none, es, _, _, _ =>
    (run (ntm.initCfg input) es).state = none ∧ ∀ i, Replays (fun _ => none) 0 (tapeOps es i)

/-- The invariant of the simulator: a configuration given by a transcript whose control checks,
the input head and output of the configuration of `ntm` it reaches, and the phase invariant. -/
def SimInv (ntm : MultiTapeNTM k Γ Λ) (cs : Cfg 2 (Sym k Γ Λ) (Phase k Λ) (input.map Sum.inl)) :
    Prop :=
  ∃ st es tp Z zp, cs = simCfg st (run (ntm.initCfg input) es).inputPos (transcriptTape es) tp Z zp
      ((run (ntm.initCfg input) es).output.map Sum.inl) ∧
    ControlOK ntm (ntm.initCfg input) es ∧ PhaseInv ntm input st es tp Z zp

lemma simInv_init : SimInv ntm ((simulator ntm).initCfg (input.map Sum.inl)) :=
  ⟨_, [], 0, _, 0, initCfg_simulator ntm, trivial, rfl, rfl, rfl, rfl⟩

/-- The invariant is kept by every step. -/
theorem SimInv.step {cs cs' : Cfg 2 (Sym k Γ Λ) (Phase k Λ) (input.map Sum.inl)}
    (h : SimInv ntm cs) (hs : (simulator ntm).Step cs cs') : SimInv ntm cs' := by
  obtain ⟨st, es, tp, Z, zp, rfl, hctrl, hph⟩ := h
  rcases st with _ | p
  · rw [step_of_halt rfl] at hs
    exact hs ▸ ⟨none, es, tp, Z, zp, rfl, hctrl, hph⟩
  obtain ⟨act, htr, rfl⟩ := hs
  cases p with
  | guess q =>
    obtain ⟨hq, rfl, rfl, rfl⟩ := hph
    obtain ⟨e, he, rfl⟩ := htr
    rw [inputSymbol_simCfg _ _ _ _ _ _ _ (run (ntm.initCfg input) es) rfl,
      bind_getLeft_map_inl] at he
    rw [guessAction_apply, update_transcriptTape]
    have hrun : run (ntm.initCfg input) (es ++ [e]) =
        e.action.apply (run (ntm.initCfg input) es) := by
      rw [run_append]; rfl
    refine ⟨some (e.action.state.elim .rewind .guess), es ++ [e],
      (es.length : ℤ) + ((if e.action.state.isSome then 1 else -1 : SignType) : ℤ),
      liftTape (fun _ => none), 0, ?_,
      (controlOK_append _ _ _).mpr ⟨hctrl, ⟨q, hq, he⟩, trivial⟩, ?_⟩
    · rw [hrun]
      simp [Action.apply, toList_map_inl]
    · cases hs : e.action.state <;> simp only [Option.elim, PhaseInv] <;> rw [hrun] <;>
        simp [Action.apply, hs]
  | rewind =>
    obtain ⟨hhalt, hlo, hhi, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    subst htr
    by_cases hT : transcriptTape es tp = none
    · have htp : tp = -1 := by
        by_contra hne
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ tp by omega)
        simp [transcriptTape_natCast, List.getElem?_eq_getElem (show j < es.length by omega)]
          at hT
      subst htp
      simp only [hT, ↓reduceIte, tapeAction_apply, writeAt_none]
      refine ⟨nextTape 0, es, 0, liftTape (fun _ => none), 0, by simp, hctrl, ?_⟩
      unfold nextTape
      split_ifs with hk
      · exact ⟨hhalt, fun i' h => by simp [Fin.lt_def] at h, 0, by simp, rfl, trivial,
          by simp, by simp⟩
      · exact ⟨hhalt, fun i => absurd i.isLt (by omega)⟩
    · have h0 : 0 ≤ tp := by
        by_contra hneg
        exact hT (by rw [show tp = -1 by omega, transcriptTape_neg_one])
      simp only [hT, ↓reduceIte, tapeAction_apply, writeAt_none]
      exact ⟨some .rewind, es, tp + ((-1 : SignType) : ℤ), liftTape (fun _ => none), 0,
        by simp, hctrl, hhalt, by simp; omega, by simp; omega, rfl, rfl⟩
  | fwd i =>
    obtain ⟨hhalt, hprev, j, hjL, rfl, hrepj, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero, simCfg_workTapeSymbols_one] at htr
    rcases Nat.lt_or_ge j es.length with hj | hj
    · have hT : transcriptTape es (j : ℤ) = some (.inr es[j]) := by
        simp [transcriptTape_natCast, List.getElem?_eq_getElem hj]
      rw [hT] at htr
      obtain ⟨hread, rfl⟩ := htr
      rw [tapeAction_apply, writeAt_liftTape, writeAt_none]
      have hjo : j < (tapeOps es i).length := by simp [hj]
      have htake : (tapeOps es i).take (j + 1) = (tapeOps es i).take j ++ [(tapeOps es i)[j]] :=
        List.take_succ_eq_append_getElem hjo
      have hr : (replay ((tapeOps es i).take j) blank0).1
          (replay ((tapeOps es i).take j) blank0).2 = es[j].reads i :=
        Option.map_injective Sum.inl_injective hread
      refine ⟨some (.fwd i), es, (j : ℤ) + ((1 : SignType) : ℤ),
        liftTape (writeAt (replay ((tapeOps es i).take j) blank0).1
          (replay ((tapeOps es i).take j) blank0).2 (es[j].action.workTapes i).1),
        (replay ((tapeOps es i).take j) blank0).2 + ((es[j].action.workTapes i).2 : ℤ),
        rfl, hctrl, hhalt, hprev, j + 1, hj, by simp, ?_, ?_, ?_⟩
      · rw [htake, replays_append]
        exact ⟨hrepj, by simpa [Replays, Entry.tapeOp] using hr⟩
      · rw [htake, replay_append]
        simp [replay, TapeOp.apply, Entry.tapeOp]
      · rw [htake, replay_append]
        simp [replay, TapeOp.apply, Entry.tapeOp]
    · obtain rfl : j = es.length := by omega
      have hT : transcriptTape es (es.length : ℤ) = none := by simp [transcriptTape_natCast]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      have htk : (tapeOps es i).take es.length = tapeOps es i := List.take_of_length_le (by simp)
      have hdr : (tapeOps es i).drop es.length = [] := List.drop_eq_nil_of_le (by simp)
      rw [htk] at hrepj ⊢
      exact ⟨some (.undoMove i), es, (es.length : ℤ) + ((-1 : SignType) : ℤ),
        _, _, rfl, hctrl, hhalt, hprev, hrepj, es.length, le_rfl,
        by simp; omega, by rw [hdr, undo_nil], by simp [hdr]⟩
  | undoMove i =>
    obtain ⟨hhalt, hprev, hrep, n, hnL, rfl, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    rcases n with _ | n
    · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by simp, transcriptTape_neg_one] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      have hR := undo_replay hrep
      refine ⟨nextTape (i.val + 1), es, 0, liftTape (fun _ => none), 0, ?_, hctrl, ?_⟩
      · simp only [List.drop_zero]
        rw [hR]
        simp
      · have hle : ∀ i' : Fin k, i'.val < i.val + 1 →
            Replays (fun _ => none) 0 (tapeOps es i') :=
          fun i' h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h => hprev i' h)
            (fun h => (Fin.ext h : i' = i) ▸ hrep)
        unfold nextTape
        split_ifs with hk
        · exact ⟨hhalt, fun i' h => hle i' h, 0, by simp, rfl, trivial, by simp, by simp⟩
        · exact ⟨hhalt, fun i' => hle i' (by omega)⟩
    · have hnl : n < es.length := by omega
      have hT : transcriptTape es (((n + 1 : ℕ) : ℤ) - 1) = some (.inr es[n]) := by
        rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; omega]
        simp [transcriptTape_natCast, List.getElem?_eq_getElem hnl]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      exact ⟨some (.undoWrite i), es, _, _, _, rfl, hctrl, hhalt, hprev, hrep, n, hnl,
        by simp, rfl, by simp [sub_eq_add_neg]⟩
  | undoWrite i =>
    obtain ⟨hhalt, hprev, hrep, n, hn, rfl, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    have hT : transcriptTape es (n : ℤ) = some (.inr es[n]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem hn]
    rw [hT] at htr
    subst htr
    rw [tapeAction_apply, writeAt_none]
    have hno : n < (tapeOps es i).length := by simp [hn]
    have hdrop : (tapeOps es i).drop n = (tapeOps es i)[n] :: (tapeOps es i).drop (n + 1) :=
      List.drop_eq_getElem_cons hno
    refine ⟨some (.undoMove i), es, (n : ℤ) + ((-1 : SignType) : ℤ),
      liftTape (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).1,
      (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).2, ?_, hctrl, hhalt, hprev,
      hrep, n, hn.le, by simp; omega, rfl, rfl⟩
    rw [hdrop, undo_cons]
    simp only [writeAt, TapeOp.undo, List.getElem_map, Entry.tapeOp, ← update_liftTape]
    simp [sub_eq_add_neg]

/-- The invariant holds along a run path that starts in it. -/
lemma SimInv.last (q : (simulator ntm).RunPath (input.map Sum.inl)) (h : SimInv ntm q.head) :
    SimInv ntm q.last := by
  induction q using RelSeries.inductionOn' with
  | singleton c => exact h
  | snoc q c hc ih => simpa using (ih (by simpa using h)).step hc

/-- **Soundness.** A halted computation path of the simulator ends with the output, under
`Sum.inl`, of a halted computation path of `ntm`. -/
theorem exists_halted_of_simulator (p : (simulator ntm).ComputationPath (input.map Sum.inl))
    (hp : p.last.Halted) :
    ∃ q : ntm.ComputationPath input, q.last.Halted ∧ p.last.output = q.last.output.map Sum.inl := by
  obtain ⟨st, es, tp, Z, zp, heq, hctrl, hph⟩ :=
    SimInv.last p.toRunPath (p.head_eq ▸ simInv_init)
  have hst : st = none := by rw [heq] at hp; exact hp
  subst hst
  obtain ⟨hhalt, hrep⟩ := hph
  obtain ⟨q, hq, -⟩ := ((isRun_iff _ _).mpr ⟨hctrl, hrep⟩).exists_computationPath
  exact ⟨q, hq ▸ hhalt, by rw [heq, hq]; rfl⟩

end Turing.MultiTapeNTM.TapeReduction
