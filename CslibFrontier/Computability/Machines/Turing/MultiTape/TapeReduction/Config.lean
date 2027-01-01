/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Machine
import Mathlib.Tactic.FinCases

/-!
# Configurations of the two-tape simulator

Vocabulary for the correctness proofs of `TapeReduction.simulator`:

* **Configurations.** A configuration of the simulator is given by its parts
  (`TapeReduction.simCfg`).
* **Tape encodings.** The transcript tape holds the entries from cell `0`
  (`TapeReduction.transcriptTape`); the scratch tape holds a tape of the simulated machine under
  `Sum.inl` (`TapeReduction.liftTape`).
* **Actions.** How the simulator's actions change such a configuration.
* **Input positions.** The input heads of the two machines correspond through `Fin.cast`, as the
  embedded input has the same length (`TapeReduction.castPos`).
* **Reachability.** `TapeReduction.Reach` is reachability in a given number of steps.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ}

/-- Reachability in exactly `n` steps. -/
def Reach {k' : ℕ} {S Q : Type*} {inp : List S} (M : MultiTapeNTM k' S Q)
    (c c' : Cfg k' S Q inp) (n : ℕ) : Prop :=
  ∃ p : M.RunPath inp, p.head = c ∧ p.last = c' ∧ p.length = n

namespace Reach

variable {k' : ℕ} {S Q : Type*} {inp : List S} {M : MultiTapeNTM k' S Q}
  {c c' c'' : Cfg k' S Q inp} {m n : ℕ}

lemma refl (c : Cfg k' S Q inp) : Reach M c c 0 := ⟨RelSeries.singleton _ c, rfl, rfl, rfl⟩

lemma single (h : M.Step c c') : Reach M c c' 1 :=
  ⟨(RelSeries.singleton _ c').cons c h, rfl, rfl, rfl⟩

lemma trans (h : Reach M c c' m) (h' : Reach M c' c'' n) : Reach M c c'' (m + n) := by
  obtain ⟨p, hp, hp', rfl⟩ := h
  obtain ⟨q, hq, hq', rfl⟩ := h'
  exact ⟨p.smash q (hp'.trans hq.symm), by simp [hp], by simp [hq'], rfl⟩

lemma step_trans (h : M.Step c c') (h' : Reach M c' c'' n) : Reach M c c'' (n + 1) := by
  simpa [Nat.add_comm] using (single h).trans h'

lemma of_eq (h : Reach M c c' m) (hmn : m = n) : Reach M c c' n := hmn ▸ h

end Reach

/-- The transcript tape: entry `j` in cell `j`, blank elsewhere. -/
def transcriptTape (es : List (Entry k Γ Λ)) : ℤ → Option (Sym k Γ Λ) :=
  fun z => if 0 ≤ z then (es[z.toNat]?).map .inr else none

/-- A tape of the simulated machine, as the scratch tape holds it. -/
def liftTape (tape : ℤ → Option Γ) : ℤ → Option (Sym k Γ Λ) :=
  fun z => (tape z).map .inl

/-- The input position of the simulator matching one of the simulated machine. -/
def castPos (p : Fin (input.length + 2)) :
    Fin ((input.map Sum.inl : List (Sym k Γ Λ)).length + 2) :=
  Fin.cast (by simp) p

/-- A configuration of the simulator, given by its parts. -/
def simCfg (st : Option (Phase k Λ)) (ip : Fin (input.length + 2))
    (T : ℤ → Option (Sym k Γ Λ)) (tp : ℤ) (Z : ℤ → Option (Sym k Γ Λ)) (zp : ℤ)
    (out : List (Sym k Γ Λ)) :
    Cfg 2 (Sym k Γ Λ) (Phase k Λ) (input.map Sum.inl) :=
  ⟨st, castPos ip, ![T, Z], ![tp, zp], out⟩

@[simp] lemma simCfg_state (st : Option (Phase k Λ)) (ip : Fin (input.length + 2))
    (T tp Z zp out) :
    (simCfg st ip T tp Z zp out).state = st := rfl

@[simp] lemma simCfg_workTapeSymbols_zero (st : Option (Phase k Λ)) (ip : Fin (input.length + 2))
    (T tp Z zp out) : (simCfg st ip T tp Z zp out).workTapeSymbols 0 = T tp := rfl

@[simp] lemma simCfg_workTapeSymbols_one (st : Option (Phase k Λ)) (ip : Fin (input.length + 2))
    (T tp Z zp out) : (simCfg st ip T tp Z zp out).workTapeSymbols 1 = Z zp := rfl

/-- The initial configuration of the simulator. -/
lemma initCfg_simulator (ntm : MultiTapeNTM k Γ Λ) :
    (simulator ntm).initCfg (input.map Sum.inl) =
      simCfg (some (.resume ntm.q₀)) (1 : Fin (input.length + 2)) (transcriptTape []) 0
        (liftTape fun _ => none) 0 [] := by
  refine Cfg.ext rfl ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) rfl
  · ext; simp [simCfg, castPos]
  · fin_cases i <;> simp [simCfg, transcriptTape, liftTape]
  · fin_cases i <;> rfl

/-- A tape action changes only the transcript and scratch tapes and the state. -/
lemma tapeAction_apply (tw : Option (Option (Sym k Γ Λ))) (tm : SignType)
    (zw : Option (Option (Sym k Γ Λ))) (zm : SignType) (nx : Option (Phase k Λ))
    (st : Option (Phase k Λ)) (ip : Fin (input.length + 2)) (T tp Z zp out) :
    (tapeAction tw tm zw zm nx).apply (simCfg st ip T tp Z zp out) =
      simCfg nx ip (writeAt T tp tw) (tp + tm) (writeAt Z zp zw) (zp + zm) out := by
  refine Cfg.ext rfl ?_ (funext fun i => ?_) (funext fun i => ?_) (by simp [Action.apply,
    tapeAction, simCfg])
  · exact moveInputPos_zero _
  · fin_cases i <;> cases tw <;> cases zw <;> rfl
  · fin_cases i <;> rfl

/-- Moving the input head commutes with the position cast. -/
private lemma moveInputPos_castPos (p : Fin (input.length + 2)) (m : SignType) :
    moveInputPos (castPos (k := k) (Λ := Λ) p) m = castPos (moveInputPos p m) := by
  ext
  have h1 := val_moveInputPos_eq (castPos (k := k) (Λ := Λ) p) m
  have h2 := val_moveInputPos_eq p m
  simp only [castPos, Fin.val_cast, List.length_map] at h1 h2 ⊢
  omega

/-- The guess action writes the entry, erases the scratch cell, moves the input head and emits
the output. -/
lemma guessAction_apply (e : Entry k Γ Λ) (st : Option (Phase k Λ))
    (ip : Fin (input.length + 2)) (T tp Z zp out) :
    (guessAction e).apply (simCfg st ip T tp Z zp out) =
      simCfg (some (e.action.state.elim (.check none) (.guess · false)))
        (moveInputPos ip e.action.inputTape) (Function.update T tp (some (.inr e))) (tp + 1)
        (Function.update Z zp none) (zp - 1) (out ++ (e.action.output.map Sum.inl).toList) := by
  refine Cfg.ext rfl (moveInputPos_castPos ip _) (funext fun i => ?_) (funext fun i => ?_) rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [Action.apply, guessAction, simCfg, sub_eq_add_neg]

/-- The simulator reads the embedded input symbol. -/
lemma inputSymbol_simCfg (st : Option (Phase k Λ)) (ip : Fin (input.length + 2)) (T tp Z zp out)
    (c : Cfg k Γ Λ input) (hc : c.inputPos = ip) :
    (simCfg st ip T tp Z zp out).inputSymbol = c.inputSymbol.map Sum.inl := by
  subst hc
  have hv : (simCfg st c.inputPos T tp Z zp out).inputPos.val = c.inputPos.val := rfl
  by_cases hb : c.inputPos.val = 0 ∨ c.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary (by simpa [hv] using hb),
      inputSymbol_eq_none_of_boundary hb]
    rfl
  · have hlt := c.inputPos.isLt
    obtain ⟨p, hp⟩ : ∃ p, c.inputPos.val = 1 + p := ⟨c.inputPos.val - 1, by omega⟩
    have hpl : p < input.length := by omega
    rw [inputSymbolInner p (hv.trans hp) (by simpa using hpl), inputSymbolInner p hp hpl]
    simp

/-! ### Tape encodings -/

lemma transcriptTape_natCast (es : List (Entry k Γ Λ)) (j : ℕ) :
    transcriptTape es (j : ℤ) = (es[j]?).map .inr := by
  simp [transcriptTape]

/-- The transcript tape holds entry `j` at cell `j`. -/
lemma transcriptTape_of_lt {es : List (Entry k Γ Λ)} {j : ℕ} (hj : j < es.length) :
    transcriptTape es (j : ℤ) = some (.inr es[j]) := by
  simp [transcriptTape_natCast, List.getElem?_eq_getElem hj]

/-- The transcript tape is blank just past the last entry. -/
lemma transcriptTape_length (es : List (Entry k Γ Λ)) :
    transcriptTape es (es.length : ℤ) = none := by
  simp [transcriptTape_natCast]

lemma transcriptTape_neg_one (es : List (Entry k Γ Λ)) : transcriptTape es (-1) = none := by
  simp [transcriptTape]

lemma update_transcriptTape (pre : List (Entry k Γ Λ)) (e : Entry k Γ Λ) :
    Function.update (transcriptTape pre) (pre.length : ℤ) (some (.inr e)) =
      transcriptTape (pre ++ [e]) := by
  funext z
  by_cases hz : z = pre.length
  · subst hz
    simp [transcriptTape]
  · rw [Function.update_of_ne hz]
    simp only [transcriptTape]
    split_ifs with h0
    · rcases lt_or_gt_of_ne (show z.toNat ≠ pre.length by omega) with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_eq_none (l := pre ++ [e]) (by simp; omega),
          List.getElem?_eq_none (l := pre) (by omega)]
    · rfl

/-- Marks kept as a prefix of a transcript: writing the next entry extends the prefix. -/
lemma update_transcriptTape_take {l : List (Entry k Γ Λ)} {m : ℕ} (hm : m < l.length) :
    Function.update (transcriptTape (l.take m)) (m : ℤ) (some (.inr l[m])) =
      transcriptTape (l.take (m + 1)) := by
  have h := update_transcriptTape (l.take m) l[m]
  rwa [List.length_take_of_le hm.le, ← List.take_succ_eq_append_getElem hm] at h

/-- Erasing the last cell of a prefix of a transcript shortens the prefix. -/
lemma update_transcriptTape_take_succ (l : List (Entry k Γ Λ)) (m : ℕ) :
    Function.update (transcriptTape (l.take (m + 1))) (m : ℤ) none = transcriptTape (l.take m) := by
  funext z
  by_cases hz : z = m
  · subst hz
    simp [transcriptTape]
  · rw [Function.update_of_ne hz]
    simp only [transcriptTape]
    split_ifs with h0
    · rcases lt_or_gt_of_ne (show z.toNat ≠ m by omega) with h | h
      · simp [h, show z.toNat < m + 1 by omega]
      · simp [show ¬ z.toNat < m by omega, show ¬ z.toNat < m + 1 by omega]
    · rfl

/-- Erasing the cell after a prefix of a transcript changes nothing. -/
lemma update_transcriptTape_take_self (l : List (Entry k Γ Λ)) (m : ℕ) :
    Function.update (transcriptTape (l.take m)) (m : ℤ) none = transcriptTape (l.take m) := by
  funext z
  by_cases hz : z = m
  · subst hz
    simp [transcriptTape]
  · rw [Function.update_of_ne hz]

lemma writeAt_liftTape (t : ℤ → Option Γ) (p : ℤ) (w : Option (Option Γ)) :
    writeAt (liftTape (k := k) (Λ := Λ) t) p (w.map (Option.map .inl)) =
      liftTape (writeAt t p w) := by
  cases w <;> funext z <;> by_cases hz : z = p <;> simp [writeAt, liftTape, Function.update, hz]

lemma update_liftTape (t : ℤ → Option Γ) (p : ℤ) (r : Option Γ) :
    Function.update (liftTape (k := k) (Λ := Λ) t) p (r.map .inl) =
      liftTape (Function.update t p r) := by
  funext z
  by_cases hz : z = p <;> simp [liftTape, Function.update, hz]

lemma bind_getLeft_map_inl (o : Option Γ) :
    (o.map Sum.inl : Option (Sym k Γ Λ)).bind Sum.getLeft? = o := by
  cases o <;> rfl

lemma toList_map_inl (o : Option Γ) :
    (o.map Sum.inl : Option (Sym k Γ Λ)).toList = o.toList.map Sum.inl := by
  cases o <;> rfl

end Turing.MultiTapeNTM.TapeReduction
