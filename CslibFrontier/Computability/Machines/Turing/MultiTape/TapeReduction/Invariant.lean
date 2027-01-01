/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Config
import Mathlib.Tactic.Ring

/-!
# The invariant of the two-tape simulator, and its step budget

Every configuration that `TapeReduction.simulator ntm` reaches is described by a transcript
(`TapeReduction.Rep`):
* the transcript tape holds a transcript whose control checks;
* the input head and the output are those of the configuration of `ntm` that the transcript
  reaches;
* the phase records how far the round has got (`TapeReduction.PhaseInv`): the marks left on the
  scratch tape while guessing, and how far verification has got.

A step of the simulator keeps this description, whatever it guesses
(`TapeReduction.PhaseInv.step`). It also lowers a budget (`TapeReduction.budget`), a bound on the
steps left given that rounds continue only from transcripts shorter than `t`. The one step that
may not lower it starts a round from a verified transcript of at least `t` entries; when every
computation path of `ntm` is shorter than `t` steps unless halted, there is no such transcript.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-- The projection of a transcript to work tape `i`. -/
abbrev tapeOps (es : List (Entry k Γ Λ)) (i : Fin k) : List (TapeOp Γ) := es.map (·.tapeOp i)

/-- A blank tape with its head at the origin. -/
abbrev blank0 : (ℤ → Option Γ) × ℤ := (fun _ => none, 0)

/-! ### Marks on the scratch tape -/

/-- The scratch cells `0, …, m - 1` hold a symbol and the others are blank. -/
def Marks (Z : ℤ → Option (Sym k Γ Λ)) (m : ℤ) : Prop := ∀ z, (Z z).isSome ↔ 0 ≤ z ∧ z < m

namespace Marks

variable {Z : ℤ → Option (Sym k Γ Λ)} {m : ℤ}

private lemma update_some (h : Marks Z m) (hm : 0 ≤ m) (s : Sym k Γ Λ) :
    Marks (Function.update Z m (some s)) (m + 1) := by
  intro z
  by_cases hz : z = m
  · subst hz
    simp [hm]
  · rw [Function.update_of_ne hz, h z]
    omega

private lemma update_none (h : Marks Z (m + 1)) : Marks (Function.update Z m none) m := by
  intro z
  by_cases hz : z = m
  · subst hz
    simp
  · rw [Function.update_of_ne hz, h z]
    omega

private lemma update_none_self (h : Marks Z m) : Marks (Function.update Z m none) m := by
  intro z
  by_cases hz : z = m
  · subst hz
    simp
  · rw [Function.update_of_ne hz, h z]

private lemma eq_blank (h : Marks Z 0) : Z = liftTape fun _ => none := by
  funext z
  have := h z
  simp only [liftTape, Option.map_none]
  cases hZ : Z z with
  | none => rfl
  | some s =>
    simp only [hZ, Option.isSome_some, true_iff] at this
    omega

lemma blank : Marks (liftTape (k := k) (Λ := Λ) fun _ : ℤ => (none : Option Γ)) 0 := by
  intro z
  simp [liftTape]

private lemma nonneg_of_isSome (h : Marks Z (m + 1)) {s : Sym k Γ Λ}
    (hs : Z m = some s) : 0 ≤ m := by
  have := (h m).mp (by simp [hs])
  omega

private lemma eq_neg_one_of_none (h : Marks Z (m + 1)) (hm : -1 ≤ m)
    (hs : Z m = none) : m = -1 := by
  have := h m
  simp only [hs, Option.isSome_none, Bool.false_eq_true, false_iff, not_and, not_lt] at this
  omega

end Marks

/-! ### The invariant -/

/-- How far the round has got, by phase.
* While resuming, the transcript is a run of `ntm` that has not halted, and one scratch cell is
  marked per entry scanned.
* While guessing, the marks count the guesses left after the current one.
* Outside the guess phase, `next` is the state the transcript reaches; during verification the
  tapes before the current one replay, and the scratch tape holds the replay or undo so far. -/
def PhaseInv (ntm : MultiTapeNTM k Γ Λ) (input : List Γ) :
    Option (Phase k Λ) → List (Entry k Γ Λ) → ℤ → (ℤ → Option (Sym k Γ Λ)) → ℤ → Prop
  | some (.resume q), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = some q ∧
      (∀ i, Replays (fun _ => none) 0 (tapeOps es i)) ∧
      0 ≤ tp ∧ tp ≤ es.length ∧ zp = tp ∧ Marks Z tp
  | some (.guess q true), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = some q ∧ tp = es.length ∧ zp = es.length ∧
      Marks Z es.length
  | some (.guess q false), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = some q ∧ tp = es.length ∧ -1 ≤ zp ∧ Marks Z (zp + 1)
  | some (.check next), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = next ∧ tp = es.length ∧ -1 ≤ zp ∧ Marks Z (zp + 1)
  | some (.rewind next), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = next ∧ -1 ≤ tp ∧ tp < es.length ∧
      Z = liftTape (fun _ => none) ∧ zp = 0
  | some (.fwd next i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = next ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      ∃ j : ℕ, j ≤ es.length ∧ tp = j ∧ Replays (fun _ => none) 0 ((tapeOps es i).take j) ∧
        Z = liftTape (replay ((tapeOps es i).take j) blank0).1 ∧
        zp = (replay ((tapeOps es i).take j) blank0).2
  | some (.undoMove next i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = next ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      Replays (fun _ => none) 0 (tapeOps es i) ∧
      ∃ n : ℕ, n ≤ es.length ∧ tp = (n : ℤ) - 1 ∧
        Z = liftTape (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).1 ∧
        zp = (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).2
  | some (.undoWrite next i), es, tp, Z, zp =>
    (run (ntm.initCfg input) es).state = next ∧
      (∀ i' < i, Replays (fun _ => none) 0 (tapeOps es i')) ∧
      Replays (fun _ => none) 0 (tapeOps es i) ∧
      ∃ (n : ℕ) (hn : n < es.length), tp = n ∧
        Z = liftTape (undo ((tapeOps es i).drop (n + 1)) (replay (tapeOps es i) blank0)).1 ∧
        zp = (undo ((tapeOps es i).drop (n + 1)) (replay (tapeOps es i) blank0)).2 -
          ((es[n].action.workTapes i).2 : ℤ)
  | none, es, _, _, _ =>
    (run (ntm.initCfg input) es).state = none ∧ ∀ i, Replays (fun _ => none) 0 (tapeOps es i)

/-- A configuration of the simulator described by a transcript `es` whose control checks, with
the input head and output of the configuration of `ntm` it reaches, and the phase invariant. -/
def Rep (ntm : MultiTapeNTM k Γ Λ) (cs : Cfg 2 (Sym k Γ Λ) (Phase k Λ) (input.map Sum.inl))
    (st : Option (Phase k Λ)) (es : List (Entry k Γ Λ)) (tp : ℤ) (Z : ℤ → Option (Sym k Γ Λ))
    (zp : ℤ) : Prop :=
  cs = simCfg st (run (ntm.initCfg input) es).inputPos (transcriptTape es) tp Z zp
      ((run (ntm.initCfg input) es).output.map Sum.inl) ∧
    ControlOK ntm (ntm.initCfg input) es ∧ PhaseInv ntm input st es tp Z zp

lemma rep_init :
    Rep ntm ((simulator ntm).initCfg (input.map Sum.inl)) (some (.resume ntm.q₀)) [] 0
      (liftTape fun _ => none) 0 :=
  ⟨initCfg_simulator ntm, trivial, rfl, fun _ => trivial, le_rfl, by simp, rfl, Marks.blank⟩

/-! ### The budget -/

/-- The steps that verify a transcript of `L` entries, from the rewind. -/
def verCost (k L : ℕ) : ℕ := L + 1 + k * (3 * L + 2)

lemma verCost_mono {L L' : ℕ} (h : L ≤ L') : verCost k L ≤ verCost k L' := by
  unfold verCost
  have := Nat.mul_le_mul_left k (show 3 * L + 2 ≤ 3 * L' + 2 by omega)
  omega

/-- The steps of a round that starts from a transcript of `W` entries and runs in full. -/
def roundCost (k W : ℕ) : ℕ := 2 * W + 4 + verCost k (2 * W + 1)

/-- The steps of the rounds from one that starts from a transcript of `W` entries, while rounds
start from transcripts shorter than `t`. -/
def future (k t W : ℕ) : ℕ := if W < t then roundCost k W + future k t (2 * W + 1) else 0
termination_by t - W

lemma future_of_lt {t W : ℕ} (h : W < t) :
    future k t W = roundCost k W + future k t (2 * W + 1) := by
  rw [future]
  simp only [h, ↓reduceIte]

/-- The rounds from one that starts from a transcript of `W` entries, while rounds start from
transcripts shorter than `t`, take at most `(6 * k + 6) * (2 * t - (W + 1))` steps. -/
theorem future_le (t W : ℕ) : future k t W ≤ (6 * k + 6) * (2 * t - (W + 1)) := by
  rw [future]
  split_ifs with h
  · have ih := future_le t (2 * W + 1)
    obtain ⟨d, rfl⟩ : ∃ d, t = W + 1 + d := ⟨t - W - 1, by omega⟩
    have h1 : 2 * (W + 1 + d) - (2 * W + 1 + 1) = 2 * d := by omega
    have h2 : 2 * (W + 1 + d) - (W + 1) = W + 1 + 2 * d := by omega
    rw [h1] at ih
    rw [h2]
    unfold roundCost verCost
    ring_nf at ih ⊢
    omega
  · exact Nat.zero_le _
termination_by t - W

/-- The steps after verification: none after a halting transcript, and the later rounds
otherwise. -/
def after (k t : ℕ) : Option Λ → ℕ → ℕ
  | none, _ => 0
  | some _, L => future k t L

/-- A bound on the steps left, from a configuration in phase `st` with a transcript of `L`
entries, transcript head `tp` and scratch head `zp`, while rounds start from transcripts shorter
than `t`. -/
def budget (t : ℕ) : Option (Phase k Λ) → ℕ → ℤ → ℤ → ℕ
  | none, _, _, _ => 0
  | some (.resume _), L, tp, _ =>
    (L - tp.toNat) + 1 + (L + 3) + verCost k (2 * L + 1) + future k t (2 * L + 1)
  | some (.guess _ true), L, _, _ => L + 3 + verCost k (2 * L + 1) + future k t (2 * L + 1)
  | some (.guess _ false), L, _, zp =>
    (zp + 1).toNat + 2 + verCost k (L + (zp + 1).toNat) + future k t (L + (zp + 1).toNat)
  | some (.check next), L, _, zp => (zp + 1).toNat + 1 + verCost k L + after k t next L
  | some (.rewind next), L, tp, _ => (tp + 2).toNat + k * (3 * L + 2) + after k t next L
  | some (.fwd next i), L, tp, _ =>
    (L - tp.toNat) + 1 + (2 * L + 1) + (k - 1 - i.val) * (3 * L + 2) + after k t next L
  | some (.undoMove next i), L, tp, _ =>
    2 * (tp + 1).toNat + 1 + (k - 1 - i.val) * (3 * L + 2) + after k t next L
  | some (.undoWrite next i), L, tp, _ =>
    2 * tp.toNat + 2 + (k - 1 - i.val) * (3 * L + 2) + after k t next L

/-! ### The step -/

/-- The phase after the tapes before `j` are verified satisfies the invariant. -/
private lemma phaseInv_nextTape {next : Option Λ} {es : List (Entry k Γ Λ)} {j : ℕ}
    (hnext : (run (ntm.initCfg input) es).state = next)
    (hprev : ∀ i' : Fin k, i'.val < j → Replays (fun _ => none) 0 (tapeOps es i'))
    (hj : j ≤ k) :
    PhaseInv ntm input (nextTape next j) es 0 (liftTape fun _ => none) 0 := by
  unfold nextTape
  split_ifs with hk
  · exact ⟨hnext, fun i' h => hprev i' h, 0, by simp, rfl, trivial, by simp, by simp⟩
  · have hall : ∀ i : Fin k, Replays (fun _ => none) 0 (tapeOps es i) :=
      fun i => hprev i (by omega)
    cases next with
    | none => exact ⟨hnext, hall⟩
    | some q => exact ⟨hnext, hall, le_rfl, by simp, rfl, Marks.blank⟩

/-- The phase after the tapes before `j` are verified has a smaller budget, unless it starts a
round from a transcript of at least `t` entries. -/
private lemma budget_nextTape {t : ℕ} {next : Option Λ} {L j : ℕ} (hj : j ≤ k) :
    budget (k := k) t (nextTape next j) L 0 0 < 1 + (k - j) * (3 * L + 2) + after k t next L ∨
      (∃ q, nextTape (k := k) next j = some (.resume q)) ∧ t ≤ L := by
  unfold nextTape
  split_ifs with hk
  · left
    have hsplit : (k - j) * (3 * L + 2) = (k - 1 - j) * (3 * L + 2) + (3 * L + 2) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    simp only [budget, Int.toNat_zero, Nat.sub_zero]
    omega
  · obtain rfl : j = k := by omega
    cases next with
    | none => left; simp [budget]
    | some q =>
      by_cases hL : L < t
      · left
        simp only [budget, after, Nat.sub_self, zero_mul, future_of_lt hL, roundCost,
          Int.toNat_zero, Nat.sub_zero, Option.map_some]
        omega
      · right
        exact ⟨⟨q, rfl⟩, by omega⟩

/-- **The step.** A step of the simulator from a configuration that is not halted keeps the
description by a transcript, and lowers the budget, unless it starts a round from a transcript of
at least `t` entries. -/
theorem PhaseInv.step (t : ℕ) {st : Option (Phase k Λ)} {es : List (Entry k Γ Λ)} {tp : ℤ}
    {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ} {cs' : Cfg 2 (Sym k Γ Λ) (Phase k Λ) (input.map Sum.inl)}
    (hctrl : ControlOK ntm (ntm.initCfg input) es) (hph : PhaseInv ntm input st es tp Z zp)
    (hst : st ≠ none)
    (hs : (simulator ntm).Step
      (simCfg st (run (ntm.initCfg input) es).inputPos (transcriptTape es) tp Z zp
        ((run (ntm.initCfg input) es).output.map Sum.inl)) cs') :
    ∃ st' es' tp' Z' zp', Rep ntm cs' st' es' tp' Z' zp' ∧
      (budget t st' es'.length tp' zp' < budget t st es.length tp zp ∨
        (∃ q, st' = some (.resume q)) ∧ t ≤ es'.length) := by
  rcases st with _ | p
  · exact absurd rfl hst
  obtain ⟨act, htr, rfl⟩ := hs
  cases p with
  | resume q =>
    obtain ⟨hq, hrep, h0, hle, rfl, hmarks⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases Nat.lt_or_ge j es.length with hj | hj
    · have hT : transcriptTape es (j : ℤ) = some (.inr es[j]) := by
        simp [transcriptTape_natCast, List.getElem?_eq_getElem hj]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none]
      refine ⟨_, es, _, _, _, ⟨rfl, hctrl, hq, hrep, by simp; omega, by simp; omega, rfl,
        by simpa [writeAt] using hmarks.update_some (by simp) (.inr es[j])⟩, Or.inl ?_⟩
      simp only [budget, SignType.coe_one]
      omega
    · obtain rfl : j = es.length := by omega
      have hT : transcriptTape es (es.length : ℤ) = none := by simp [transcriptTape_natCast]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      refine ⟨_, es, _, _, _, ⟨rfl, hctrl, hq, by simp, by simp, by simpa using hmarks⟩,
        Or.inl ?_⟩
      simp only [budget, Int.toNat_natCast, Nat.sub_self]
      omega
  | guess q first =>
    have hguess : ∀ (e : Entry k Γ Λ) (hq : (run (ntm.initCfg input) es).state = some q)
        (htp : tp = es.length)
        (he : ntm.Tr q (run (ntm.initCfg input) es).inputSymbol e.reads e.action)
        (hz0 : 0 ≤ zp) (hm : Marks (Function.update Z zp none) zp),
        ∃ st' es' tp' Z' zp', Rep ntm ((guessAction e).apply
          (simCfg (some (.guess q first)) (run (ntm.initCfg input) es).inputPos
            (transcriptTape es) tp Z zp ((run (ntm.initCfg input) es).output.map Sum.inl)))
          st' es' tp' Z' zp' ∧ es'.length = es.length + 1 ∧ zp' = zp - 1 ∧
          ((∃ q', st' = some (.guess q' false)) ∨ st' = some (.check none)) := by
      intro e hq htp he hz0 hm
      subst htp
      rw [guessAction_apply, update_transcriptTape]
      have hrun : run (ntm.initCfg input) (es ++ [e]) =
          e.action.apply (run (ntm.initCfg input) es) := by
        rw [run_append]; rfl
      have hctrl' : ControlOK ntm (ntm.initCfg input) (es ++ [e]) :=
        (controlOK_append _ _ _).mpr ⟨hctrl, ⟨q, hq, he⟩, trivial⟩
      have hcfg : simCfg (some (e.action.state.elim (.check none) (.guess · false)))
          (moveInputPos (run (ntm.initCfg input) es).inputPos e.action.inputTape)
          (transcriptTape (es ++ [e])) ((es.length : ℤ) + 1) (Function.update Z zp none) (zp - 1)
          ((run (ntm.initCfg input) es).output.map Sum.inl ++
            (e.action.output.map Sum.inl).toList) =
          simCfg (some (e.action.state.elim (.check none) (.guess · false)))
            (run (ntm.initCfg input) (es ++ [e])).inputPos (transcriptTape (es ++ [e]))
            ((es ++ [e]).length : ℤ) (Function.update Z zp none) (zp - 1)
            ((run (ntm.initCfg input) (es ++ [e])).output.map Sum.inl) := by
        rw [hrun]
        simp [Action.apply, toList_map_inl]
      have hzm : Marks (Function.update Z zp none) (zp - 1 + 1) := by simpa using hm
      cases hs : e.action.state with
      | none =>
        rw [hs] at hcfg
        refine ⟨_, es ++ [e], _, _, _, ⟨hcfg, hctrl', ?_⟩, by simp, rfl, Or.inr rfl⟩
        simp only [Option.elim_none, PhaseInv]
        exact ⟨by rw [hrun]; simp [Action.apply, hs], trivial, by omega, hzm⟩
      | some q' =>
        rw [hs] at hcfg
        refine ⟨_, es ++ [e], _, _, _, ⟨hcfg, hctrl', ?_⟩, by simp, rfl, Or.inl ⟨q', rfl⟩⟩
        simp only [Option.elim_some, PhaseInv]
        exact ⟨by rw [hrun]; simp [Action.apply, hs], trivial, by omega, hzm⟩
    cases first with
    | true =>
      obtain ⟨hq, rfl, rfl, hmarks⟩ := hph
      simp only [simulator, simTr] at htr
      obtain ⟨e, he, rfl⟩ := htr
      rw [inputSymbol_simCfg _ _ _ _ _ _ _ (run (ntm.initCfg input) es) rfl,
        bind_getLeft_map_inl] at he
      obtain ⟨st', es', tp', Z', zp', hrep', hlen, rfl, hst'⟩ :=
        hguess e hq rfl he (by simp) hmarks.update_none_self
      refine ⟨st', es', tp', Z', _, hrep', Or.inl ?_⟩
      rcases hst' with ⟨q', rfl⟩ | rfl
      · have hW : es'.length + ((es.length : ℤ) - 1 + 1).toNat = 2 * es.length + 1 := by omega
        simp only [budget, hW]
        omega
      · have := verCost_mono (k := k) (show es'.length ≤ 2 * es.length + 1 by omega)
        simp only [budget, after]
        omega
    | false =>
      obtain ⟨hq, rfl, hzp, hmarks⟩ := hph
      simp only [simulator, simTr, simCfg_workTapeSymbols_one] at htr
      cases hZ : Z zp with
      | none =>
        rw [hZ] at htr
        subst htr
        obtain rfl := hmarks.eq_neg_one_of_none hzp hZ
        rw [tapeAction_apply, writeAt_none, writeAt_none]
        refine ⟨_, es, _, _, _, ⟨rfl, hctrl, hq, by simp, by simp, by simpa using hmarks⟩,
          Or.inl ?_⟩
        simp [budget, after]
      | some s =>
        rw [hZ] at htr
        obtain ⟨e, he, rfl⟩ := htr
        rw [inputSymbol_simCfg _ _ _ _ _ _ _ (run (ntm.initCfg input) es) rfl,
          bind_getLeft_map_inl] at he
        have hz0 := hmarks.nonneg_of_isSome hZ
        obtain ⟨st', es', tp', Z', zp', hrep', hlen, rfl, hst'⟩ :=
          hguess e hq rfl he hz0 hmarks.update_none
        refine ⟨st', es', tp', Z', _, hrep', Or.inl ?_⟩
        rcases hst' with ⟨q', rfl⟩ | rfl
        · have hW : es'.length + (zp - 1 + 1).toNat = es.length + (zp + 1).toNat := by omega
          simp only [budget, hW]
          omega
        · have := verCost_mono (k := k)
            (show es'.length ≤ es.length + (zp + 1).toNat by omega)
          simp only [budget, after]
          omega
  | check next =>
    obtain ⟨hnext, rfl, hzp, hmarks⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_one] at htr
    cases hZ : Z zp with
    | none =>
      rw [hZ] at htr
      subst htr
      obtain rfl := hmarks.eq_neg_one_of_none hzp hZ
      obtain rfl := (show Marks Z 0 by simpa using hmarks).eq_blank
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      refine ⟨_, es, _, _, _, ⟨rfl, hctrl, hnext, by simp, by simp, rfl, by simp⟩, Or.inl ?_⟩
      simp only [budget, verCost, SignType.coe_neg_one]
      omega
    | some s =>
      rw [hZ] at htr
      subst htr
      have hz0 := hmarks.nonneg_of_isSome hZ
      rw [tapeAction_apply, writeAt_none]
      refine ⟨_, es, _, _, _, ⟨rfl, hctrl, hnext, by simp, by simp; omega,
        by simpa [writeAt] using hmarks.update_none⟩, Or.inl ?_⟩
      simp only [budget, SignType.coe_neg_one]
      omega
  | rewind next =>
    obtain ⟨hnext, hlo, hhi, rfl, rfl⟩ := hph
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
      refine ⟨nextTape next 0, es, 0, liftTape (fun _ => none), 0,
        ⟨by simp, hctrl, phaseInv_nextTape hnext (fun i' h => by simp at h) (Nat.zero_le k)⟩, ?_⟩
      rcases budget_nextTape (t := t) (next := next) (L := es.length) (Nat.zero_le k) with h | h
      · left
        simp only [budget, Nat.sub_zero] at h ⊢
        omega
      · exact Or.inr h
    · have h0 : 0 ≤ tp := by
        by_contra hneg
        exact hT (by rw [show tp = -1 by omega, transcriptTape_neg_one])
      simp only [hT, ↓reduceIte, tapeAction_apply, writeAt_none]
      refine ⟨some (.rewind next), es, tp + ((-1 : SignType) : ℤ), liftTape (fun _ => none), 0,
        ⟨by simp, hctrl, hnext, by simp; omega, by simp; omega, rfl, rfl⟩, Or.inl ?_⟩
      simp only [budget, SignType.coe_neg_one]
      omega
  | fwd next i =>
    obtain ⟨hnext, hprev, j, hjL, rfl, hrepj, rfl, rfl⟩ := hph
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
      refine ⟨some (.fwd next i), es, (j : ℤ) + ((1 : SignType) : ℤ),
        liftTape (writeAt (replay ((tapeOps es i).take j) blank0).1
          (replay ((tapeOps es i).take j) blank0).2 (es[j].action.workTapes i).1),
        (replay ((tapeOps es i).take j) blank0).2 + ((es[j].action.workTapes i).2 : ℤ),
        ⟨rfl, hctrl, hnext, hprev, j + 1, hj, by simp, ?_, ?_, ?_⟩, Or.inl ?_⟩
      · rw [htake, replays_append]
        exact ⟨hrepj, by simpa [Replays, Entry.tapeOp] using hr⟩
      · rw [htake, replay_append]
        simp [replay, TapeOp.apply, Entry.tapeOp]
      · rw [htake, replay_append]
        simp [replay, TapeOp.apply, Entry.tapeOp]
      · simp only [budget, SignType.coe_one]
        omega
    · obtain rfl : j = es.length := by omega
      have hT : transcriptTape es (es.length : ℤ) = none := by simp [transcriptTape_natCast]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      have htk : (tapeOps es i).take es.length = tapeOps es i := List.take_of_length_le (by simp)
      have hdr : (tapeOps es i).drop es.length = [] := List.drop_eq_nil_of_le (by simp)
      rw [htk] at hrepj ⊢
      refine ⟨some (.undoMove next i), es, (es.length : ℤ) + ((-1 : SignType) : ℤ),
        _, _, ⟨rfl, hctrl, hnext, hprev, hrepj, es.length, le_rfl,
        by simp; omega, by rw [hdr, undo_nil], by simp [hdr]⟩, Or.inl ?_⟩
      simp only [budget, SignType.coe_neg_one]
      omega
  | undoMove next i =>
    obtain ⟨hnext, hprev, hrep, n, hnL, rfl, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    rcases n with _ | n
    · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by simp, transcriptTape_neg_one] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      have hR := undo_replay hrep
      have hle : ∀ i' : Fin k, i'.val < i.val + 1 → Replays (fun _ => none) 0 (tapeOps es i') :=
        fun i' h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h => hprev i' h)
          (fun h => (Fin.ext h : i' = i) ▸ hrep)
      refine ⟨nextTape next (i.val + 1), es, 0, liftTape (fun _ => none), 0,
        ⟨?_, hctrl, phaseInv_nextTape hnext hle i.isLt⟩, ?_⟩
      · simp only [List.drop_zero]
        rw [hR]
        simp
      · rcases budget_nextTape (t := t) (next := next) (L := es.length) i.isLt with h | h
        · left
          have hki : k - (i.val + 1) = k - 1 - i.val := by omega
          rw [hki] at h
          refine lt_of_lt_of_le h ?_
          simp only [budget]
          omega
        · exact Or.inr h
    · have hnl : n < es.length := by omega
      have hT : transcriptTape es (((n + 1 : ℕ) : ℤ) - 1) = some (.inr es[n]) := by
        rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; omega]
        simp [transcriptTape_natCast, List.getElem?_eq_getElem hnl]
      rw [hT] at htr
      subst htr
      rw [tapeAction_apply, writeAt_none, writeAt_none]
      refine ⟨some (.undoWrite next i), es, _, _, _, ⟨rfl, hctrl, hnext, hprev, hrep, n, hnl,
        by simp, rfl, by simp [sub_eq_add_neg]⟩, Or.inl ?_⟩
      simp only [budget, SignType.coe_zero]
      omega
  | undoWrite next i =>
    obtain ⟨hnext, hprev, hrep, n, hn, rfl, rfl, rfl⟩ := hph
    simp only [simulator, simTr, simCfg_workTapeSymbols_zero] at htr
    have hT : transcriptTape es (n : ℤ) = some (.inr es[n]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem hn]
    rw [hT] at htr
    subst htr
    rw [tapeAction_apply, writeAt_none]
    have hno : n < (tapeOps es i).length := by simp [hn]
    have hdrop : (tapeOps es i).drop n = (tapeOps es i)[n] :: (tapeOps es i).drop (n + 1) :=
      List.drop_eq_getElem_cons hno
    refine ⟨some (.undoMove next i), es, (n : ℤ) + ((-1 : SignType) : ℤ),
      liftTape (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).1,
      (undo ((tapeOps es i).drop n) (replay (tapeOps es i) blank0)).2, ⟨?_, hctrl, hnext, hprev,
      hrep, n, hn.le, by simp; omega, rfl, rfl⟩, Or.inl ?_⟩
    · rw [hdrop, undo_cons]
      simp only [writeAt, TapeOp.undo, List.getElem_map, Entry.tapeOp, ← update_liftTape]
      simp [sub_eq_add_neg]
    · simp only [budget, SignType.coe_neg_one]
      omega

end Turing.MultiTapeNTM.TapeReduction
