/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Transcript
public import Mathlib.Data.Fin.VecNotation

/-!
# The two-tape guess-and-verify simulator

`TapeReduction.simulator ntm` simulates a nondeterministic machine `ntm` with `k` work tapes on
two work tapes. Its symbols are those of `ntm` together with transcript entries
(`TapeReduction.Sym`), and it runs on the input embedded by `Sum.inl`.

* **Guess** (`Phase.guess q`). The simulator keeps the state of `ntm` in its own state, reads the
  input symbol, and guesses an entry: recorded work-tape reads and an action that `ntm` relates
  to them. It writes the entry on the transcript tape (work tape 0), moves its input head and
  emits output as the action says. This checks the control of the transcript as it is written
  (`TapeReduction.ControlOK`). When the action halts, the transcript is complete.
* **Rewind** (`Phase.rewind`) to the first entry.
* **Replay** (`Phase.fwd i`), for each work tape `i` of `ntm` in turn: the projection of the
  transcript to tape `i` is replayed on the scratch tape (work tape 1), confirming each recorded
  read (`TapeReduction.Replays`). A wrong read has no transition.
* **Undo** (`Phase.undoMove i`, `Phase.undoWrite i`): back through the transcript, each operation
  is undone, restoring the symbol it read (`TapeReduction.undo_replay`). This leaves the scratch
  tape blank with its head at the origin, ready for the next tape.

After the last tape the simulator halts.

## Main definitions

* `Turing.MultiTapeNTM.TapeReduction.Phase`: the control phases.
* `Turing.MultiTapeNTM.TapeReduction.simulator`: the two-tape simulator.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*}

/-- The symbols of the simulator: those of the simulated machine, and transcript entries. -/
abbrev Sym (k : ℕ) (Γ Λ : Type*) := Γ ⊕ Entry k Γ Λ

/-- The control phases of the simulator. -/
inductive Phase (k : ℕ) (Λ : Type*)
  /-- guessing the transcript, with the simulated machine in state `q` -/
  | guess (q : Λ)
  /-- moving the transcript head back to the first entry -/
  | rewind
  /-- replaying work tape `i` on the scratch tape -/
  | fwd (i : Fin k)
  /-- undoing work tape `i`: move the scratch head back -/
  | undoMove (i : Fin k)
  /-- undoing work tape `i`: restore the symbol read -/
  | undoWrite (i : Fin k)

/-- The replay of work tape `j`, or halting if there is none. -/
def nextTape (j : ℕ) : Option (Phase k Λ) :=
  if h : j < k then some (.fwd ⟨j, h⟩) else none

/-- An action on the transcript tape (0) and the scratch tape (1) only. -/
def tapeAction (tWrite : Option (Option (Sym k Γ Λ))) (tMove : SignType)
    (zWrite : Option (Option (Sym k Γ Λ))) (zMove : SignType) (next : Option (Phase k Λ)) :
    Action 2 (Sym k Γ Λ) (Phase k Λ) :=
  ⟨0, ![(tWrite, tMove), (zWrite, zMove)], none, next⟩

/-- The action recording a guessed entry: write it on the transcript tape, and move the input
head and emit output as its action does. After a halting action, the transcript head moves back
onto the entries. -/
def guessAction (e : Entry k Γ Λ) : Action 2 (Sym k Γ Λ) (Phase k Λ) :=
  ⟨e.action.inputTape,
    ![(some (some (.inr e)), if e.action.state.isSome then 1 else -1), (none, 0)],
    e.action.output.map .inl, some (e.action.state.elim .rewind .guess)⟩

/-- The transition relation of the simulator. -/
def simTr (ntm : MultiTapeNTM k Γ Λ) :
    Phase k Λ → Option (Sym k Γ Λ) → (Fin 2 → Option (Sym k Γ Λ)) →
      Action 2 (Sym k Γ Λ) (Phase k Λ) → Prop
  | .guess q, a, _, act =>
    ∃ e : Entry k Γ Λ, ntm.Tr q (a.bind Sum.getLeft?) e.reads e.action ∧ act = guessAction e
  | .rewind, _, w, act =>
    act = if w 0 = none then tapeAction none 1 none 0 (nextTape 0)
      else tapeAction none (-1) none 0 (some .rewind)
  | .fwd i, _, w, act =>
    match w 0 with
    | some (.inr e) => w 1 = (e.reads i).map .inl ∧
        act = tapeAction none 1 ((e.action.workTapes i).1.map (Option.map .inl))
          (e.action.workTapes i).2 (some (.fwd i))
    | none => act = tapeAction none (-1) none 0 (some (.undoMove i))
    | some (.inl _) => False
  | .undoMove i, _, w, act =>
    match w 0 with
    | some (.inr e) =>
      act = tapeAction none 0 none (-(e.action.workTapes i).2) (some (.undoWrite i))
    | none => act = tapeAction none 1 none 0 (nextTape (i.val + 1))
    | some (.inl _) => False
  | .undoWrite i, _, w, act =>
    match w 0 with
    | some (.inr e) =>
      act = tapeAction none (-1) (some ((e.reads i).map .inl)) 0 (some (.undoMove i))
    | _ => False

/-- The two-tape guess-and-verify simulator of `ntm`. -/
def simulator (ntm : MultiTapeNTM k Γ Λ) : MultiTapeNTM 2 (Sym k Γ Λ) (Phase k Λ) where
  q₀ := .guess ntm.q₀
  Tr := simTr ntm

end Turing.MultiTapeNTM.TapeReduction
