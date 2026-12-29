/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Complete
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Sound

/-!
# Nondeterministic tape reduction to two work tapes

Every nondeterministic machine `ntm` with `k` work tapes is simulated by a nondeterministic
machine with two work tapes, `TapeReduction.simulator ntm`, which guesses a transcript of a run of
`ntm` and then checks it one work tape at a time.
The simulator runs on the input embedded by `Sum.inl`, and its halted computation paths are
exactly those of `ntm`, with the same output under `Sum.inl`:

* every halted computation path of `ntm` of time `T` is matched by a halted computation path of
  the simulator of time at most `(3 * k + 2) * T + 2 * k`
  (`Turing.MultiTapeNTM.TapeReduction.exists_simulator_of_halted`);
* every halted computation path of the simulator is matched by a halted computation path of
  `ntm` (`Turing.MultiTapeNTM.TapeReduction.exists_halted_of_simulator`).

The time bound is for a path that halts, as in acceptance by some computation within the bound.
Paths of the simulator that guess a wrong transcript may run on while guessing, or end stuck; they
never halt.

Tape reduction for nondeterministic machines is classical: Book, Greibach and Wegbreit (1970)
prove it through abstract families of languages. This construction follows the outline that Li
gives in Lemma 1 of his thesis (pp. 25–26), crediting the result to them: guess the computation,
then verify it one tape at a time. The outline does not fix a machine model or a time constant;
the model, the details and the bound here are this library's, and no correspondence with either
text is claimed.

## Main results

* `Turing.MultiTapeNTM.TapeReduction.exists_simulator_of_halted`: completeness, with the time
  bound.
* `Turing.MultiTapeNTM.TapeReduction.exists_halted_of_simulator`: soundness.
* `Turing.MultiTapeNTM.TapeReduction.exists_halted_simulator_iff`: the halted outputs agree.

## References

* [R. V. Book, S. A. Greibach, B. Wegbreit, *Time- and tape-bounded Turing acceptors and AFLs*]
* [M. Li, *Lower Bounds in Computational Complexity*, PhD thesis, Cornell University, 1985,
  https://hdl.handle.net/1813/6503]
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-- **Completeness.** A halted computation path of `ntm` of time `T` is matched by a halted
computation path of the two-tape simulator, of time at most `(3 * k + 2) * T + 2 * k`, with the
same output under `Sum.inl`. -/
theorem exists_simulator_of_halted (q : ntm.ComputationPath input) (hq : q.last.Halted) :
    ∃ p : (simulator ntm).ComputationPath (input.map Sum.inl), p.last.Halted ∧
      p.last.output = q.last.output.map Sum.inl ∧ p.time ≤ (3 * k + 2) * q.time + 2 * k := by
  obtain ⟨r, hrh, hrl, hrlen, -⟩ := MultiTapeNTM.RunPath.exists_running q.toRunPath hq
  obtain ⟨es, hrun, hlast, hlen⟩ := exists_isRun_of_relSeries r
  rw [hrh, q.head_eq] at hrun hlast
  have hhalt : (run (ntm.initCfg input) es).state = none := by rw [hlast, hrl]; exact hq
  have hne : es ≠ [] := by
    rintro rfl
    simp at hhalt
  obtain ⟨p, hph, hpl, hplen⟩ := reach_halted hrun hne hhalt
  refine ⟨⟨p, hph⟩, by rw [hpl]; rfl, by rw [hpl, hlast, hrl]; rfl, ?_⟩
  change p.length ≤ _
  rw [hplen, hlen]
  have : r.length ≤ q.time := hrlen
  have := Nat.mul_le_mul_left (3 * k + 2) this
  omega

/-- The halted outputs of the simulator are those of `ntm`, under `Sum.inl`. -/
theorem exists_halted_simulator_iff (out : List Γ) :
    (∃ p : (simulator ntm).ComputationPath (input.map Sum.inl), p.last.Halted ∧
      p.last.output = out.map Sum.inl) ↔
    ∃ q : ntm.ComputationPath input, q.last.Halted ∧ q.last.output = out := by
  constructor
  · rintro ⟨p, hp, hout⟩
    obtain ⟨q, hq, hpq⟩ := exists_halted_of_simulator p hp
    exact ⟨q, hq, List.map_injective_iff.mpr Sum.inl_injective (hpq.symm.trans hout)⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hout, -⟩ := exists_simulator_of_halted q hq
    exact ⟨p, hp, hout⟩

end Turing.MultiTapeNTM.TapeReduction
