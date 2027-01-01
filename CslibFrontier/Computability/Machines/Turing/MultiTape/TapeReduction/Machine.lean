/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Transcript
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fin.VecNotation

/-!
# The two-tape guess-and-verify simulator

`TapeReduction.simulator ntm` simulates a nondeterministic machine `ntm` with `k` work tapes on
two work tapes. Its symbols are those of `ntm` together with transcript entries
(`TapeReduction.Sym`), and it runs on the input embedded by `Sum.inl`.

It guesses a transcript of a run of `ntm` on its transcript tape (work tape 0) in rounds, and
verifies the whole transcript after each round on its scratch tape (work tape 1). A round that
starts from a verified transcript of `L` entries guesses `L + 1` more, so the transcript has
`0, 1, 3, 7, …` entries before each round. A verified transcript is a run of `ntm`, so a guess
that goes wrong is caught within a constant factor of the length of a run of `ntm`, and every
computation path of the simulator is short when every computation path of `ntm` is.

* **Resume** (`Phase.resume q`). Scan the transcript, writing a mark on the scratch tape for each
  entry. The marks count the guesses of the round.
* **Guess** (`Phase.guess q first`). The simulator keeps the state of `ntm` in its own state,
  reads the input symbol, and guesses an entry: recorded work-tape reads and an action that `ntm`
  relates to them. It writes the entry on the transcript tape, moves its input head and emits
  output as the action says, and uses up a mark. This checks the control of the transcript as it
  is written (`TapeReduction.ControlOK`). The round ends when the marks run out, or when the
  action halts.
* **Check** (`Phase.check next`): erase any marks left, and step back onto the transcript.
* **Rewind** (`Phase.rewind next`) to the first entry.
* **Replay** (`Phase.fwd next i`), for each work tape `i` of `ntm` in turn: the projection of the
  transcript to tape `i` is replayed on the scratch tape, confirming each recorded read
  (`TapeReduction.Replays`). A wrong read has no transition.
* **Undo** (`Phase.undoMove next i`, `Phase.undoWrite next i`): back through the transcript, each
  operation is undone, restoring the symbol it read (`TapeReduction.undo_replay`). This leaves
  the scratch tape blank with its head at the origin, ready for the next tape.

After the last tape the simulator halts if the transcript ended with a halting action
(`next = none`), and starts the next round otherwise.

## Main definitions

* `Turing.MultiTapeNTM.TapeReduction.Phase`: the control phases.
* `Turing.MultiTapeNTM.TapeReduction.Phase.instFinite`: finitely many phases when `Λ` is finite;
  with `Turing.MultiTapeNTM.TapeReduction.Entry.instFinite`, the simulator's symbols
  (`TapeReduction.Sym`) are finite when `Γ` and `Λ` are.
* `Turing.MultiTapeNTM.TapeReduction.simulator`: the two-tape simulator.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*}

/-- The symbols of the simulator: those of the simulated machine, and transcript entries. -/
abbrev Sym (k : ℕ) (Γ Λ : Type*) := Γ ⊕ Entry k Γ Λ

/-- The control phases of the simulator. In the verification phases, `next` is the state in which
the simulated machine continues after the transcript, or `none` if the transcript halts. -/
inductive Phase (k : ℕ) (Λ : Type*)
  /-- marking one scratch cell per transcript entry, before guessing in state `q` -/
  | resume (q : Λ)
  /-- guessing the transcript, with the simulated machine in state `q`; the first guess of a
  round does not use up a mark -/
  | guess (q : Λ) (first : Bool)
  /-- erasing the marks left, then stepping back onto the transcript -/
  | check (next : Option Λ)
  /-- moving the transcript head back to the first entry -/
  | rewind (next : Option Λ)
  /-- replaying work tape `i` on the scratch tape -/
  | fwd (next : Option Λ) (i : Fin k)
  /-- undoing work tape `i`: move the scratch head back -/
  | undoMove (next : Option Λ) (i : Fin k)
  /-- undoing work tape `i`: restore the symbol read -/
  | undoWrite (next : Option Λ) (i : Fin k)

/-- With finitely many states of the simulated machine, the simulator has finitely many phases. -/
instance Phase.instFinite [Finite Λ] : Finite (Phase k Λ) :=
  Finite.of_surjective
    (Sum.elim Phase.resume <| Sum.elim (fun p : Λ × Bool => .guess p.1 p.2) <|
      Sum.elim Phase.check <| Sum.elim Phase.rewind <|
      Sum.elim (fun p : Option Λ × Fin k => .fwd p.1 p.2) <|
      Sum.elim (fun p : Option Λ × Fin k => .undoMove p.1 p.2)
        (fun p : Option Λ × Fin k => .undoWrite p.1 p.2))
    fun
      | .resume q => ⟨.inl q, rfl⟩
      | .guess q b => ⟨.inr (.inl (q, b)), rfl⟩
      | .check n => ⟨.inr (.inr (.inl n)), rfl⟩
      | .rewind n => ⟨.inr (.inr (.inr (.inl n))), rfl⟩
      | .fwd n i => ⟨.inr (.inr (.inr (.inr (.inl (n, i))))), rfl⟩
      | .undoMove n i => ⟨.inr (.inr (.inr (.inr (.inr (.inl (n, i)))))), rfl⟩
      | .undoWrite n i => ⟨.inr (.inr (.inr (.inr (.inr (.inr (n, i)))))), rfl⟩

/-- The replay of work tape `j`; after the last tape, halting, or the next round. -/
def nextTape (next : Option Λ) (j : ℕ) : Option (Phase k Λ) :=
  if h : j < k then some (.fwd next ⟨j, h⟩) else next.map .resume

/-- An action on the transcript tape (0) and the scratch tape (1) only. -/
def tapeAction (tWrite : Option (Option (Sym k Γ Λ))) (tMove : SignType)
    (zWrite : Option (Option (Sym k Γ Λ))) (zMove : SignType) (next : Option (Phase k Λ)) :
    Action 2 (Sym k Γ Λ) (Phase k Λ) :=
  ⟨0, ![(tWrite, tMove), (zWrite, zMove)], none, next⟩

/-- The action recording a guessed entry: write it on the transcript tape, use up the mark under
the scratch head, and move the input head and emit output as its action does. -/
def guessAction (e : Entry k Γ Λ) : Action 2 (Sym k Γ Λ) (Phase k Λ) :=
  ⟨e.action.inputTape, ![(some (some (.inr e)), 1), (some none, -1)],
    e.action.output.map .inl, some (e.action.state.elim (.check none) (.guess · false))⟩

/-- The transition relation of the simulator. -/
def simTr (ntm : MultiTapeNTM k Γ Λ) :
    Phase k Λ → Option (Sym k Γ Λ) → (Fin 2 → Option (Sym k Γ Λ)) →
      Action 2 (Sym k Γ Λ) (Phase k Λ) → Prop
  | .resume q, _, w, act =>
    match w 0 with
    | some (.inr e) => act = tapeAction none 1 (some (some (.inr e))) 1 (some (.resume q))
    | none => act = tapeAction none 0 none 0 (some (.guess q true))
    | some (.inl _) => False
  | .guess q first, a, w, act =>
    match first, w 1 with
    | false, none => act = tapeAction none 0 none 0 (some (.check (some q)))
    | _, _ => ∃ e : Entry k Γ Λ, ntm.Tr q (a.bind Sum.getLeft?) e.reads e.action ∧
        act = guessAction e
  | .check next, _, w, act =>
    match w 1 with
    | none => act = tapeAction none (-1) none 1 (some (.rewind next))
    | some _ => act = tapeAction none 0 (some none) (-1) (some (.check next))
  | .rewind next, _, w, act =>
    act = if w 0 = none then tapeAction none 1 none 0 (nextTape next 0)
      else tapeAction none (-1) none 0 (some (.rewind next))
  | .fwd next i, _, w, act =>
    match w 0 with
    | some (.inr e) => w 1 = (e.reads i).map .inl ∧
        act = tapeAction none 1 ((e.action.workTapes i).1.map (Option.map .inl))
          (e.action.workTapes i).2 (some (.fwd next i))
    | none => act = tapeAction none (-1) none 0 (some (.undoMove next i))
    | some (.inl _) => False
  | .undoMove next i, _, w, act =>
    match w 0 with
    | some (.inr e) =>
      act = tapeAction none 0 none (-(e.action.workTapes i).2) (some (.undoWrite next i))
    | none => act = tapeAction none 1 none 0 (nextTape next (i.val + 1))
    | some (.inl _) => False
  | .undoWrite next i, _, w, act =>
    match w 0 with
    | some (.inr e) =>
      act = tapeAction none (-1) (some ((e.reads i).map .inl)) 0 (some (.undoMove next i))
    | _ => False

/-- The two-tape guess-and-verify simulator of `ntm`. -/
def simulator (ntm : MultiTapeNTM k Γ Λ) : MultiTapeNTM 2 (Sym k Γ Λ) (Phase k Λ) where
  q₀ := .resume ntm.q₀
  Tr := simTr ntm

end Turing.MultiTapeNTM.TapeReduction
