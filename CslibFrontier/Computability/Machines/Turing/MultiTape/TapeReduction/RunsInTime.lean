/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Sound
import Mathlib.Tactic.Ring

/-!
# Every computation path of the two-tape simulator is short

If every computation path of `ntm` of `t` steps has halted, then every computation path of
`TapeReduction.simulator ntm` of `(12 * k + 12) * t` steps has halted
(`TapeReduction.runsInTime_simulator`).

A round of the simulator starts only from a verified transcript, which is a computation path of
`ntm` that has not halted, so it starts from a transcript shorter than `t`. The rounds double the
transcript, and a round is bounded by its own marks and transcript, however the simulator
guesses. So the budget (`TapeReduction.budget`) falls with every step of a running path
(`TapeReduction.budget_last`), and its initial value is linear in `t`
(`TapeReduction.future_le`).
-/

public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-- Along a run path that has not halted, from a configuration described by a transcript, the
budget falls by at least one per step, when every verified transcript that has not halted is
shorter than `t`. -/
theorem budget_last (t : ℕ)
    (hshort : ∀ es : List (Entry k Γ Λ), ControlOK ntm (ntm.initCfg input) es →
      (∀ i, Replays (fun _ => none) 0 (tapeOps es i)) →
      (run (ntm.initCfg input) es).state ≠ none → es.length < t)
    (q : (simulator ntm).RunPath (input.map Sum.inl)) {st : Option (Phase k Λ)}
    {es : List (Entry k Γ Λ)} {tp : ℤ} {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ}
    (h : Rep ntm q.head st es tp Z zp) (hlast : q.last.state ≠ none) :
    ∃ st' es' tp' Z' zp', Rep ntm q.last st' es' tp' Z' zp' ∧
      budget t st' es'.length tp' zp' + q.length ≤ budget t st es.length tp zp := by
  induction q using RelSeries.inductionOn' with
  | singleton c => exact ⟨_, _, _, _, _, h, by simp⟩
  | snoc q c hc ih =>
    change (simulator ntm).Step q.last c at hc
    simp only [RelSeries.last_snoc] at hlast ⊢
    have hq : q.last.state ≠ none := by
      intro hh
      exact hlast (((step_of_halt hh).mp hc) ▸ hh)
    obtain ⟨st₁, es₁, tp₁, Z₁, zp₁, ⟨heq, hctrl, hph⟩, hb⟩ := ih (by simpa using h) hq
    rw [heq] at hc hq
    obtain ⟨st₂, es₂, tp₂, Z₂, zp₂, hrep₂, hlt | ⟨⟨q', rfl⟩, hge⟩⟩ :=
      PhaseInv.step t hctrl hph hq hc
    · refine ⟨st₂, es₂, tp₂, Z₂, zp₂, hrep₂, ?_⟩
      simp only [RelSeries.snoc_length]
      omega
    · obtain ⟨-, hctrl₂, hstate, hrep, -⟩ := hrep₂
      exact absurd (hshort es₂ hctrl₂ hrep (by rw [hstate]; simp)) (by omega)

/-- A verified transcript that has not halted is shorter than `t`, when every computation path
of `ntm` of `t` steps has halted. -/
private lemma length_lt_of_runsInTime {t : ℕ} (ht : ntm.RunsInTime input t)
    (es : List (Entry k Γ Λ))
    (hctrl : ControlOK ntm (ntm.initCfg input) es)
    (hrep : ∀ i, Replays (fun _ => none) 0 (tapeOps es i))
    (hrun : (run (ntm.initCfg input) es).state ≠ none) : es.length < t := by
  obtain ⟨p, hp, hlen⟩ := ((isRun_iff _ _).mpr ⟨hctrl, hrep⟩).exists_computationPath
  by_contra hge
  exact hrun (hp ▸ ht p (by change t ≤ p.length; omega))

/-- **Time transfer.** If every computation path of `ntm` of `t` steps has halted, then every
computation path of the two-tape simulator of `(12 * k + 12) * t` steps has halted. -/
theorem runsInTime_simulator {t : ℕ} (ht : ntm.RunsInTime input t) :
    (simulator ntm).RunsInTime (input.map Sum.inl) ((12 * k + 12) * t) := by
  have ht1 : 1 ≤ t := by
    by_contra h0
    have := ht ⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩ (by simp; omega)
    exact absurd this (by simp [Cfg.Halted, initCfg])
  intro p hp
  by_contra hlast
  obtain ⟨st', es', tp', Z', zp', -, hb⟩ :=
    budget_last t (length_lt_of_runsInTime ht) p.toRunPath (p.head_eq ▸ rep_init) hlast
  have hf := future_le (k := k) t 1
  change (12 * k + 12) * t ≤ p.length at hp
  simp only [budget, verCost, Int.toNat_zero, List.length_nil] at hb
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h2 : 2 * (s + 1) - (1 + 1) = 2 * s := by omega
  rw [h2] at hf
  ring_nf at hb hf hp
  omega

end Turing.MultiTapeNTM.TapeReduction
