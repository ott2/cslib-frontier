/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Invariant

/-!
# Soundness of the two-tape simulator

Every configuration that `TapeReduction.simulator ntm` reaches is described by a transcript
(`TapeReduction.Rep`), since the description holds initially and every step keeps it, whatever
the simulator guesses. A halted configuration has verified every work tape of a transcript that
ends halted, so that transcript is a run of `ntm` that ends halted, with the same output
(`TapeReduction.exists_halted_of_simulator`).
-/

public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-- Along a run path that starts at a configuration described by a transcript, the last
configuration is described by a transcript. -/
private lemma exists_rep_last (q : (simulator ntm).RunPath (input.map Sum.inl))
    {st : Option (Phase k Λ)} {es : List (Entry k Γ Λ)} {tp : ℤ} {Z : ℤ → Option (Sym k Γ Λ)}
    {zp : ℤ} (h : Rep ntm q.head st es tp Z zp) :
    ∃ st es tp Z zp, Rep ntm q.last st es tp Z zp := by
  induction q using RelSeries.inductionOn' with
  | singleton c => exact ⟨_, _, _, _, _, h⟩
  | snoc q c hc ih =>
    obtain ⟨st, es, tp, Z, zp, heq, hctrl, hph⟩ := ih (by simpa using h)
    simp only [RelSeries.last_snoc]
    change (simulator ntm).Step q.last c at hc
    rw [heq] at hc
    rcases st with _ | p
    · rw [(step_of_halt rfl).mp hc]
      exact ⟨none, es, tp, Z, zp, rfl, hctrl, hph⟩
    · obtain ⟨st', es', tp', Z', zp', hrep', -⟩ := PhaseInv.step 0 hctrl hph (by simp) hc
      exact ⟨st', es', tp', Z', zp', hrep'⟩

/-- **Soundness.** A halted computation path of the simulator ends with the output, under
`Sum.inl`, of a halted computation path of `ntm`. -/
theorem exists_halted_of_simulator (p : (simulator ntm).ComputationPath (input.map Sum.inl))
    (hp : p.last.Halted) :
    ∃ q : ntm.ComputationPath input, q.last.Halted ∧ p.last.output = q.last.output.map Sum.inl := by
  obtain ⟨st, es, tp, Z, zp, heq, hctrl, hph⟩ :=
    exists_rep_last p.toRunPath (p.head_eq ▸ rep_init)
  have hst : st = none := by rw [heq] at hp; exact hp
  subst hst
  obtain ⟨hhalt, hrep⟩ := hph
  obtain ⟨q, hq, -⟩ := ((isRun_iff _ _).mpr ⟨hctrl, hrep⟩).exists_computationPath
  exact ⟨q, hq ▸ hhalt, by rw [heq, hq]; rfl⟩

end Turing.MultiTapeNTM.TapeReduction
