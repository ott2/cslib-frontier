/-
Copyright (c) 2027 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction

/-!
# Collected results: nondeterministic tape reduction to two work tapes

Registers the library-original tape-reduction theorems in the native nondeterministic multitape
model (`original := true`, `sources := []`). The result is classical; the scope credits it and
says what is specific to this model. No correspondence with a cited endpoint is claimed (#25609).
-/

register_result "multitape-ntm-tape-reduction" where
  title := "Nondeterministic tape reduction: a nondeterministic machine with k work tapes is \
    simulated by one with two work tapes, with the same halted outputs, within (12k + 12) times \
    the time of a halted path, and within (12k + 12) t steps on every path when every path of \
    the original halts within t steps"
  topic := "time complexity"
  original := true
  sources := []
  theorems := [Turing.MultiTapeNTM.TapeReduction.exists_simulator_of_halted,
    Turing.MultiTapeNTM.TapeReduction.exists_halted_simulator_iff]
  corollaries := [Turing.MultiTapeNTM.TapeReduction.exists_halted_of_simulator,
    Turing.MultiTapeNTM.TapeReduction.runsInTime_simulator]
  scope := "Library-original statement in the native nondeterministic multitape model; the \
    result is classical. The model is this library's: ntm : Turing.MultiTapeNTM k Γ Λ has a \
    read-only input tape holding the input between two blank end cells, its head moving both \
    ways; k work tapes, infinite in both directions and initially blank, with heads starting at \
    cell 0; a write-only output tape receiving at most one symbol per step; and a transition \
    relation, so a configuration may have several successors or none. One alphabet Γ serves all \
    tapes, the blank is not in Γ, and k counts the work tapes only. The time of a computation \
    path is its number of steps; a halted path is one whose last configuration has no state. \
    Statement: the simulator TapeReduction.simulator ntm has two work tapes, the alphabet \
    Γ ⊕ Entry k Γ Λ and the states Phase k Λ (finite when Γ and Λ are), and runs on the input \
    embedded by Sum.inl. Every halted computation path of ntm of time T is matched by a halted \
    computation path of the simulator of time at most (12 * k + 12) * T with the output \
    embedded by Sum.inl; every halted computation path of the simulator is matched by a halted \
    computation path of ntm with the corresponding output; and if ntm.RunsInTime input t (every \
    computation path of t steps has halted) then the simulator runs in time \
    (12 * k + 12) * t on input.map Sum.inl. No clock or constructibility is assumed. The \
    simulator guesses a transcript of a run of ntm in rounds that double its length and checks \
    it one work tape at a time on a scratch tape after each round. Historical credit: tape \
    reduction for nondeterministic machines is due to BookGreibachWegbreit1970, who prove it \
    through abstract families of languages; the construction follows the outline in Li1985, \
    Lemma 1, pp. 25-26, which credits the result to them: guess the computation, then verify it \
    tape by tape. No correspondence with either is claimed: the outline does not fix a machine \
    model (where the input is, which tapes are counted, the acceptance notion) and states the \
    time without a constant; the rounds, the model and the bounds are this library's. The \
    comparison is in the module docstring of TapeReduction.lean and tracked in #25609."
