/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Nondeterministic

/-!
# Transcripts of nondeterministic runs, checked tape by tape

A transcript records each step of a run of a nondeterministic multitape machine as an entry: the
symbols the step read on the work tapes and the action it took (`TapeReduction.Entry`). A
transcript *is a run* from a configuration (`TapeReduction.IsRun`) when every entry is a
transition of the machine from the configuration reached so far, and its recorded reads are the
symbols under the work heads there.

This splits into checks that each look at one part of the configuration
(`TapeReduction.isRun_iff`): a *control* check of the states, the transition relation and the
input head (`TapeReduction.ControlOK`), which takes the recorded reads on trust, and one *replay*
check for each work tape (`TapeReduction.Replays`), which runs the projection of the transcript to
that tape and confirms each recorded read. The replay of a tape only sees that tape. The tape
reduction (`TapeReduction.simulator`) rests on this factorisation: a machine with few tapes
guesses a transcript, checks the control as it guesses, and then replays the work tapes one at a
time on a single scratch tape.

A transcript that is a run is exactly a series of running steps of the machine
(`TapeReduction.IsRun.exists_relSeries`, `TapeReduction.exists_isRun_of_relSeries`).

## Main definitions

* `Turing.MultiTapeNTM.TapeReduction.Entry`, `Turing.MultiTapeNTM.TapeReduction.TapeOp`: a step
  as recorded, and its projection to one work tape.
* `Turing.MultiTapeNTM.TapeReduction.Entry.instFinite`: finitely many entries when the symbols
  and states are finite.
* `Turing.MultiTapeNTM.TapeReduction.IsRun`: a transcript is a run.
* `Turing.MultiTapeNTM.TapeReduction.ControlOK`, `Turing.MultiTapeNTM.TapeReduction.Replays`:
  the control check and the replay of one work tape.

## Main results

* `Turing.MultiTapeNTM.TapeReduction.isRun_iff`: a transcript is a run exactly when its control
  checks and every work tape replays.
* `Turing.MultiTapeNTM.TapeReduction.IsRun.exists_relSeries`,
  `Turing.MultiTapeNTM.TapeReduction.exists_isRun_of_relSeries`: runs are series of running
  steps.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- One step of a run as a transcript records it: the symbols read on the work tapes and the
action taken. -/
structure Entry (k : ℕ) (Symbol State : Type*) where
  /-- the symbols under the work heads before the step -/
  reads : Fin k → Option Symbol
  /-- the action taken -/
  action : Action k Symbol State

/-- With finitely many symbols and states, there are finitely many transcript entries. -/
instance Entry.instFinite [Finite Symbol] [Finite State] : Finite (Entry k Symbol State) :=
  Finite.of_injective (fun e : Entry k Symbol State => (e.reads, e.action)) fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- What one step does to one work tape: the symbol it reads there, the optional write, and the
head move. -/
structure TapeOp (Symbol : Type*) where
  /-- the symbol under the head before the step -/
  read : Option Symbol
  /-- the symbol written, if any -/
  write : Option (Option Symbol)
  /-- the head move -/
  move : SignType

/-- The projection of an entry to work tape `i`. -/
def Entry.tapeOp (e : Entry k Symbol State) (i : Fin k) : TapeOp Symbol :=
  ⟨e.reads i, (e.action.workTapes i).1, (e.action.workTapes i).2⟩

/-- Write an optional symbol at a head position. -/
def writeAt (tape : ℤ → Option Symbol) (pos : ℤ) : Option (Option Symbol) → ℤ → Option Symbol
  | none => tape
  | some s => Function.update tape pos s

@[simp] lemma writeAt_none (tape : ℤ → Option Symbol) (pos : ℤ) : writeAt tape pos none = tape :=
  rfl

/-- The configuration reached by applying the actions of a transcript in turn. -/
def run (c : Cfg k Symbol State input) (es : List (Entry k Symbol State)) :
    Cfg k Symbol State input :=
  es.foldl (fun c e => e.action.apply c) c

@[simp] lemma run_nil (c : Cfg k Symbol State input) : run c [] = c := rfl

@[simp] lemma run_cons (c : Cfg k Symbol State input) (e : Entry k Symbol State)
    (es : List (Entry k Symbol State)) : run c (e :: es) = run (e.action.apply c) es := rfl

/-- A transcript is a run of `ntm` from `c`: each entry is a transition from the configuration
reached so far, whose recorded reads are the symbols under the work heads there. -/
def IsRun (ntm : MultiTapeNTM k Symbol State) :
    Cfg k Symbol State input → List (Entry k Symbol State) → Prop
  | _, [] => True
  | c, e :: es => (∃ q, c.state = some q ∧ ntm.Tr q c.inputSymbol e.reads e.action) ∧
      e.reads = c.workTapeSymbols ∧ IsRun ntm (e.action.apply c) es

/-- The control check: each entry is a transition from the state reached so far, reading the
input under the input head and, on the work tapes, the recorded reads. It only depends on the
state and the input head (`TapeReduction.controlOK_congr`). -/
def ControlOK (ntm : MultiTapeNTM k Symbol State) :
    Cfg k Symbol State input → List (Entry k Symbol State) → Prop
  | _, [] => True
  | c, e :: es => (∃ q, c.state = some q ∧ ntm.Tr q c.inputSymbol e.reads e.action) ∧
      ControlOK ntm (e.action.apply c) es

/-- The replay of one work tape from given contents and head position: each operation reads the
symbol it records, then writes and moves. -/
def Replays : (ℤ → Option Symbol) → ℤ → List (TapeOp Symbol) → Prop
  | _, _, [] => True
  | tape, pos, op :: ops =>
    tape pos = op.read ∧ Replays (writeAt tape pos op.write) (pos + op.move) ops

/-- The control check depends on a configuration only through its state and input head. -/
lemma controlOK_congr {ntm : MultiTapeNTM k Symbol State} {c c' : Cfg k Symbol State input}
    (hs : c.state = c'.state) (hp : c.inputPos = c'.inputPos) (es : List (Entry k Symbol State)) :
    ControlOK ntm c es ↔ ControlOK ntm c' es := by
  induction es generalizing c c' with
  | nil => simp [ControlOK]
  | cons e es ih =>
    have hi : c.inputSymbol = c'.inputSymbol := by simp [Cfg.inputSymbol, hp]
    simp only [ControlOK, hs, hi]
    exact and_congr_right fun _ => ih rfl (by simp [Action.apply, hp])

private lemma workTapes_apply (a : Action k Symbol State) (c : Cfg k Symbol State input)
    (i : Fin k) :
    (a.apply c).workTapes i = writeAt (c.workTapes i) (c.workTapePos i) (a.workTapes i).1 := by
  simp only [Action.apply]
  cases (a.workTapes i).1 <;> rfl

/-- **Factorisation.** A transcript is a run exactly when its control checks and its projection
to every work tape replays from that tape's contents and head. -/
theorem isRun_iff {ntm : MultiTapeNTM k Symbol State} (c : Cfg k Symbol State input)
    (es : List (Entry k Symbol State)) :
    IsRun ntm c es ↔
      ControlOK ntm c es ∧
        ∀ i, Replays (c.workTapes i) (c.workTapePos i) (es.map (·.tapeOp i)) := by
  induction es generalizing c with
  | nil => simp [IsRun, ControlOK, Replays]
  | cons e es ih =>
    have hr : e.reads = c.workTapeSymbols ↔ ∀ i, c.workTapes i (c.workTapePos i) = e.reads i :=
      ⟨fun h i => by simp [h, Cfg.workTapeSymbols], fun h => funext fun i => (h i).symm⟩
    simp only [IsRun, ControlOK, List.map_cons, Replays, ih, hr, Entry.tapeOp, ← workTapes_apply,
      forall_and]
    simp only [Action.apply_workTapePos]
    tauto

/-- A transcript that is a run is a series of running steps, from its start to the configuration
it reaches, with one step per entry. -/
theorem IsRun.exists_relSeries {ntm : MultiTapeNTM k Symbol State} {c : Cfg k Symbol State input}
    {es : List (Entry k Symbol State)} (h : IsRun ntm c es) :
    ∃ p : RelSeries (ntm.runningStepRel input), p.head = c ∧ p.last = run c es ∧
      p.length = es.length := by
  induction es generalizing c with
  | nil => exact ⟨RelSeries.singleton _ c, rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨⟨q, hq, htr⟩, hreads, hrest⟩ := h
    obtain ⟨p, hhead, hlast, hlen⟩ := ih hrest
    have hstep : (c, p.head) ∈ ntm.runningStepRel input := by
      refine ⟨by simp [Cfg.Halted, hq], ?_⟩
      simp only [Step, hq, hhead]
      exact ⟨e.action, hreads ▸ htr, rfl⟩
    refine ⟨p.cons c hstep, rfl, by simp [hlast], ?_⟩
    change 0 + p.length + 1 = es.length + 1
    omega

/-- A series of running steps is recorded by a transcript that is a run, with one entry per
step. -/
theorem exists_isRun_of_relSeries {ntm : MultiTapeNTM k Symbol State}
    (p : RelSeries (ntm.runningStepRel input)) :
    ∃ es : List (Entry k Symbol State), IsRun ntm p.head es ∧ run p.head es = p.last ∧
      es.length = p.length := by
  induction p using RelSeries.inductionOn with
  | singleton c => exact ⟨[], trivial, rfl, rfl⟩
  | cons p c hc ih =>
    obtain ⟨es, hrun, hlast, hlen⟩ := ih
    obtain ⟨hnh, hstep⟩ := hc
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hnh
    simp only [Step, hq] at hstep
    obtain ⟨a, htr, ha⟩ := hstep
    refine ⟨⟨c.workTapeSymbols, a⟩ :: es, ⟨⟨q, hq, htr⟩, rfl, ha ▸ hrun⟩, ?_, ?_⟩
    · simpa [ha] using hlast
    · change es.length + 1 = 0 + p.length + 1
      omega

/-! ### Replaying one tape, and undoing the replay -/

/-- Apply an operation to a tape and head position, without checking its read. -/
def TapeOp.apply (op : TapeOp Symbol) (s : (ℤ → Option Symbol) × ℤ) :
    (ℤ → Option Symbol) × ℤ :=
  (writeAt s.1 s.2 op.write, s.2 + op.move)

/-- Undo an operation: move the head back, and restore the symbol the operation read. -/
def TapeOp.undo (op : TapeOp Symbol) (s : (ℤ → Option Symbol) × ℤ) :
    (ℤ → Option Symbol) × ℤ :=
  (Function.update s.1 (s.2 - op.move) op.read, s.2 - op.move)

/-- Apply operations in order. -/
def replay (ops : List (TapeOp Symbol)) (s : (ℤ → Option Symbol) × ℤ) :
    (ℤ → Option Symbol) × ℤ :=
  ops.foldl (fun s op => op.apply s) s

/-- Undo operations, the last one first. -/
def undo (ops : List (TapeOp Symbol)) (s : (ℤ → Option Symbol) × ℤ) :
    (ℤ → Option Symbol) × ℤ :=
  ops.foldr (fun op s => op.undo s) s

@[simp] lemma replay_nil (s : (ℤ → Option Symbol) × ℤ) : replay [] s = s := rfl

@[simp] lemma replay_cons (op : TapeOp Symbol) (ops : List (TapeOp Symbol))
    (s : (ℤ → Option Symbol) × ℤ) : replay (op :: ops) s = replay ops (op.apply s) := rfl

@[simp] lemma replay_append (ops ops' : List (TapeOp Symbol)) (s : (ℤ → Option Symbol) × ℤ) :
    replay (ops ++ ops') s = replay ops' (replay ops s) := List.foldl_append ..

@[simp] lemma undo_nil (s : (ℤ → Option Symbol) × ℤ) : undo [] s = s := rfl

@[simp] lemma undo_cons (op : TapeOp Symbol) (ops : List (TapeOp Symbol))
    (s : (ℤ → Option Symbol) × ℤ) : undo (op :: ops) s = op.undo (undo ops s) := rfl

/-- A replay checks the read of a prefix, and then the rest from where the prefix left off. -/
lemma replays_append {tape : ℤ → Option Symbol} {pos : ℤ} (ops ops' : List (TapeOp Symbol)) :
    Replays tape pos (ops ++ ops') ↔
      Replays tape pos ops ∧
        Replays (replay ops (tape, pos)).1 (replay ops (tape, pos)).2 ops' := by
  induction ops generalizing tape pos with
  | nil => simp [Replays]
  | cons op ops ih => simp [Replays, ih, TapeOp.apply, and_assoc]

/-- Undoing an operation whose read was right restores the tape and the head. -/
private lemma TapeOp.undo_apply {op : TapeOp Symbol} {tape : ℤ → Option Symbol} {pos : ℤ}
    (h : tape pos = op.read) : op.undo (op.apply (tape, pos)) = (tape, pos) := by
  obtain ⟨r, w, m⟩ := op
  subst h
  cases w <;> simp [TapeOp.undo, TapeOp.apply, writeAt]

/-- **Undo.** Undoing a replay whose reads were all right, the last operation first, restores the
tape and the head it started from. -/
theorem undo_replay {tape : ℤ → Option Symbol} {pos : ℤ} {ops : List (TapeOp Symbol)}
    (h : Replays tape pos ops) : undo ops (replay ops (tape, pos)) = (tape, pos) := by
  induction ops generalizing tape pos with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨hr, hrest⟩ := h
    rw [replay_cons, undo_cons]
    simp only [TapeOp.apply] at hrest ⊢
    rw [ih hrest]
    exact TapeOp.undo_apply hr

/-- Along a transcript, each work tape and its head evolve by the replay of the transcript's
projection to that tape. -/
private lemma run_workTape (c : Cfg k Symbol State input) (es : List (Entry k Symbol State))
    (i : Fin k) :
    ((run c es).workTapes i, (run c es).workTapePos i) =
      replay (es.map (·.tapeOp i)) (c.workTapes i, c.workTapePos i) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [run_cons, ih, List.map_cons, replay_cons]
    simp [TapeOp.apply, Entry.tapeOp, workTapes_apply]

/-! ### Appending to a transcript -/

lemma run_append (c : Cfg k Symbol State input) (es es' : List (Entry k Symbol State)) :
    run c (es ++ es') = run (run c es) es' := List.foldl_append ..

/-- The control of a transcript checks exactly when that of a prefix does, and then that of the
rest from where the prefix leads. -/
lemma controlOK_append {ntm : MultiTapeNTM k Symbol State} (c : Cfg k Symbol State input)
    (es es' : List (Entry k Symbol State)) :
    ControlOK ntm c (es ++ es') ↔ ControlOK ntm c es ∧ ControlOK ntm (run c es) es' := by
  induction es generalizing c with
  | nil => simp [ControlOK]
  | cons e es ih => simp [ControlOK, ih, and_assoc]

/-- A transcript that is a run from the initial configuration is a computation path. -/
theorem IsRun.exists_computationPath {ntm : MultiTapeNTM k Symbol State}
    {es : List (Entry k Symbol State)} (h : IsRun ntm (ntm.initCfg input) es) :
    ∃ p : ntm.ComputationPath input, p.last = run (ntm.initCfg input) es ∧
      p.length = es.length := by
  obtain ⟨p, hhead, hlast, hlen⟩ := h.exists_relSeries
  let f : (ntm.runningStepRel input).Hom (ntm.stepRel input) := ⟨id, fun h => h.2⟩
  exact ⟨⟨p.map f, by simpa [f] using hhead⟩, by simpa [f] using hlast, by simpa using hlen⟩

end Turing.MultiTapeNTM.TapeReduction
