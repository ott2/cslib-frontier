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
# Completeness of the two-tape simulator

A halting run of `ntm` is reproduced by `TapeReduction.simulator ntm`, which guesses its
transcript, rewinds, and replays and undoes each work tape. The phases take `L`, `L` and
`3 * L + 2` steps per work tape on a transcript of `L` entries.
-/

@[expose] public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-! ### Tape encodings -/

lemma transcriptTape_natCast (es : List (Entry k Γ Λ)) (j : ℕ) :
    transcriptTape es (j : ℤ) = (es[j]?).map .inr := by
  simp [transcriptTape]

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

lemma writeAt_liftTape (t : ℤ → Option Γ) (p : ℤ) (w : Option (Option Γ)) :
    writeAt (liftTape (k := k) (Λ := Λ) t) p (w.map (Option.map .inl)) =
      liftTape (writeAt t p w) := by
  cases w <;> funext z <;> by_cases hz : z = p <;> simp [writeAt, liftTape, Function.update, hz]

lemma update_liftTape (t : ℤ → Option Γ) (p : ℤ) (r : Option Γ) :
    Function.update (liftTape (k := k) (Λ := Λ) t) p (r.map .inl) =
      liftTape (Function.update t p r) := by
  funext z
  by_cases hz : z = p <;> simp [liftTape, Function.update, hz]

private lemma bind_getLeft_map_inl (o : Option Γ) :
    (o.map Sum.inl : Option (Sym k Γ Λ)).bind Sum.getLeft? = o := by
  cases o <;> rfl

private lemma toList_map_inl (o : Option Γ) :
    (o.map Sum.inl : Option (Sym k Γ Λ)).toList = o.toList.map Sum.inl := by
  cases o <;> rfl

/-! ### Steps of the simulator -/

/-- A step of the simulator by an action its relation allows. -/
lemma step_simCfg {p : Phase k Λ} {ip : Fin (input.length + 2)} {T : ℤ → Option (Sym k Γ Λ)}
    {tp : ℤ} {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ} {out : List (Sym k Γ Λ)}
    {act : Action 2 (Sym k Γ Λ) (Phase k Λ)}
    (h : simTr ntm p (simCfg (some p) ip T tp Z zp out).inputSymbol
      (simCfg (some p) ip T tp Z zp out).workTapeSymbols act) :
    (simulator ntm).Step (simCfg (some p) ip T tp Z zp out)
      (act.apply (simCfg (some p) ip T tp Z zp out)) :=
  ⟨act, h, rfl⟩

/-! ### Guessing -/

/-- One guessing step, for an entry that the simulated machine takes from `c`. -/
lemma step_guess {c : Cfg k Γ Λ input} {q : Λ} {e : Entry k Γ Λ}
    (he : ntm.Tr q c.inputSymbol e.reads e.action) (pre : List (Entry k Γ Λ))
    (Z : ℤ → Option (Sym k Γ Λ)) :
    (simulator ntm).Step
      (simCfg (some (.guess q)) c.inputPos (transcriptTape pre) pre.length Z 0
        (c.output.map .inl))
      (simCfg (some (e.action.state.elim .rewind .guess)) (e.action.apply c).inputPos
        (transcriptTape (pre ++ [e]))
        (pre.length + ((if e.action.state.isSome then 1 else -1 : SignType) : ℤ)) Z 0
        ((e.action.apply c).output.map .inl)) := by
  have hstep := step_simCfg (ntm := ntm) (act := guessAction e) (p := .guess q)
    (ip := c.inputPos) (T := transcriptTape pre) (tp := pre.length) (Z := Z) (zp := 0)
    (out := c.output.map .inl) ⟨e, by
      rw [inputSymbol_simCfg _ _ _ _ _ _ _ c rfl, bind_getLeft_map_inl]
      exact he, rfl⟩
  rw [guessAction_apply, update_transcriptTape] at hstep
  simpa [Action.apply, toList_map_inl] using hstep

/-- **Guessing.** A transcript whose control checks from `c` and whose last entry halts is
written in one step per entry, ending in the rewind phase on the next-to-last entry. -/
theorem reach_guess (Z : ℤ → Option (Sym k Γ Λ)) :
    ∀ (es : List (Entry k Γ Λ)) (c : Cfg k Γ Λ input) (q : Λ) (pre : List (Entry k Γ Λ)),
      c.state = some q → ControlOK ntm c es → es ≠ [] → (run c es).state = none →
      Reach (simulator ntm)
        (simCfg (some (.guess q)) c.inputPos (transcriptTape pre) pre.length Z 0
          (c.output.map .inl))
        (simCfg (some .rewind) (run c es).inputPos (transcriptTape (pre ++ es))
          ((pre ++ es).length - 2) Z 0 ((run c es).output.map .inl))
        es.length
  | [], _, _, _, _, _, hne, _ => absurd rfl hne
  | e :: es, c, q, pre, hq, ⟨⟨q', hq', he⟩, hrest⟩, _, hhalt => by
    obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
    have hstep := step_guess (ntm := ntm) he pre Z
    cases es with
    | nil =>
      have hs : e.action.state = none := hhalt
      simp only [hs, Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        at hstep
      refine (Reach.single hstep).of_eq rfl |> fun h => ?_
      convert h using 2 <;> simp
      omega
    | cons e' es =>
      obtain ⟨q'', hq''⟩ : ∃ q'', (e.action.apply c).state = some q'' := by
        obtain ⟨⟨q'', h, _⟩, _⟩ := hrest
        exact ⟨q'', h⟩
      have hs : e.action.state = some q'' := hq''
      simp only [hs, Option.elim_some, Option.isSome_some, ↓reduceIte] at hstep
      have ih := reach_guess Z (e' :: es) (e.action.apply c) q'' (pre ++ [e]) hq'' hrest
        (List.cons_ne_nil _ _) hhalt
      have h := Reach.step_trans hstep (by
        convert ih using 2
        simp)
      convert h using 2 <;> simp

/-- A step of the simulator by a tape action its relation allows. -/
lemma step_tapeAction {p : Phase k Λ} {ip : Fin (input.length + 2)}
    {T : ℤ → Option (Sym k Γ Λ)} {tp : ℤ} {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ}
    {out : List (Sym k Γ Λ)} {tw : Option (Option (Sym k Γ Λ))} {tm : SignType}
    {zw : Option (Option (Sym k Γ Λ))} {zm : SignType} {nx : Option (Phase k Λ)}
    (h : simTr ntm p (simCfg (some p) ip T tp Z zp out).inputSymbol
      (simCfg (some p) ip T tp Z zp out).workTapeSymbols (tapeAction tw tm zw zm nx)) :
    (simulator ntm).Step (simCfg (some p) ip T tp Z zp out)
      (simCfg nx ip (writeAt T tp tw) (tp + tm) (writeAt Z zp zw) (zp + zm) out) := by
  simpa [tapeAction_apply] using step_simCfg h

/-! ### Rewinding -/

/-- **Rewind.** From cell `n - 1` of a transcript of at least `n` entries, the transcript head
returns to cell `0` in `n + 1` steps, where the first replay begins. -/
theorem reach_rewind (es : List (Entry k Γ Λ)) (ip : Fin (input.length + 2))
    (Z : ℤ → Option (Sym k Γ Λ)) (zp : ℤ) (out : List (Sym k Γ Λ)) :
    ∀ n ≤ es.length, Reach (simulator ntm)
      (simCfg (some .rewind) ip (transcriptTape es) ((n : ℤ) - 1) Z zp out)
      (simCfg (nextTape 0) ip (transcriptTape es) 0 Z zp out) (n + 1)
  | 0, _ => by
    have h := step_tapeAction (ntm := ntm) (p := .rewind) (ip := ip) (T := transcriptTape es)
      (tp := -1) (Z := Z) (zp := zp) (out := out) (tw := none) (tm := 1) (zw := none) (zm := 0)
      (nx := nextTape 0) (by simp [simTr, transcriptTape_neg_one])
    exact Reach.single (by simpa [writeAt] using h)
  | n + 1, hn => by
    have hT : transcriptTape es (n : ℤ) = some (.inr es[n]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem (show n < es.length by omega)]
    have h := step_tapeAction (ntm := ntm) (p := .rewind) (ip := ip) (T := transcriptTape es)
      (tp := n) (Z := Z) (zp := zp) (out := out) (tw := none) (tm := -1) (zw := none) (zm := 0)
      (nx := some .rewind) (by simp [simTr, hT])
    refine Reach.step_trans ?_ (reach_rewind es ip Z zp out n (by omega))
    convert h using 2 <;> simp [writeAt, sub_eq_add_neg]

/-! ### Replaying and undoing one tape -/

/-- **Replay.** Replaying the rest of the projection of a transcript to tape `i`, from cell `j`
of the transcript, takes one step per entry, and one more to turn back onto the last entry. -/
theorem reach_fwd (es : List (Entry k Γ Λ)) (i : Fin k) (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ))
    (hrep : Replays (fun _ => none) 0 (es.map (·.tapeOp i))) :
    ∀ m j, j + m = es.length → Reach (simulator ntm)
      (simCfg (some (.fwd i)) ip (transcriptTape es) j
        (liftTape (replay ((es.map (·.tapeOp i)).take j) (fun _ => none, 0)).1)
        (replay ((es.map (·.tapeOp i)).take j) (fun _ => none, 0)).2 out)
      (simCfg (some (.undoMove i)) ip (transcriptTape es) (es.length - 1)
        (liftTape (replay (es.map (·.tapeOp i)) (fun _ => none, 0)).1)
        (replay (es.map (·.tapeOp i)) (fun _ => none, 0)).2 out)
      (m + 1)
  | 0, j, hj => by
    obtain rfl : j = es.length := by omega
    have hT : transcriptTape es (es.length : ℤ) = none := by simp [transcriptTape_natCast]
    have h := step_tapeAction (ntm := ntm) (p := .fwd i) (ip := ip) (T := transcriptTape es)
      (tp := es.length)
      (Z := liftTape (replay ((es.map (·.tapeOp i)).take es.length) (fun _ => none, 0)).1)
      (zp := (replay ((es.map (·.tapeOp i)).take es.length) (fun _ => none, 0)).2)
      (out := out) (tw := none) (tm := -1) (zw := none) (zm := 0) (nx := some (.undoMove i))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    refine Reach.single ?_
    convert h using 2 <;> simp [writeAt, sub_eq_add_neg, List.take_of_length_le]
  | m + 1, j, hj => by
    set ops := es.map (·.tapeOp i) with hops
    have hjl : j < es.length := by omega
    have hjo : j < ops.length := by simpa [hops] using hjl
    have hT : transcriptTape es (j : ℤ) = some (.inr es[j]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem hjl]
    have hsplit : ops = ops.take j ++ (ops[j] :: ops.drop (j + 1)) := by
      rw [← List.drop_eq_getElem_cons hjo, List.take_append_drop]
    have hread : (replay (ops.take j) (fun _ => none, 0)).1
        (replay (ops.take j) (fun _ => none, 0)).2 = es[j].reads i := by
      have h' := hrep
      rw [hsplit] at h'
      have := ((replays_append _ _).mp h').2
      simp only [Replays] at this
      simpa [hops, Entry.tapeOp] using this.1
    have h := step_tapeAction (ntm := ntm) (p := .fwd i) (ip := ip) (T := transcriptTape es)
      (tp := j) (Z := liftTape (replay (ops.take j) (fun _ => none, 0)).1)
      (zp := (replay (ops.take j) (fun _ => none, 0)).2) (out := out) (tw := none) (tm := 1)
      (zw := (es[j].action.workTapes i).1.map (Option.map .inl))
      (zm := (es[j].action.workTapes i).2) (nx := some (.fwd i))
      (by
        simp only [simTr, simCfg_workTapeSymbols_zero, simCfg_workTapeSymbols_one, hT]
        exact ⟨by simp [liftTape, hread], trivial⟩)
    refine Reach.step_trans ?_ (reach_fwd es i ip out hrep m (j + 1) (by omega))
    have htake : ops.take (j + 1) = ops.take j ++ [ops[j]] := List.take_succ_eq_append_getElem hjo
    convert h using 2
    · simp [writeAt]
    · push_cast; rfl
    · rw [htake, replay_append, writeAt_liftTape]
      simp [replay, TapeOp.apply, hops, Entry.tapeOp]
    · rw [htake, replay_append]
      simp [replay, TapeOp.apply, hops, Entry.tapeOp]

/-- **Undo.** Undoing the projection of a transcript to tape `i` back from cell `n - 1` takes two
steps per entry, and one more to start the next replay. -/
theorem reach_undo (es : List (Entry k Γ Λ)) (i : Fin k) (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ)) (R : (ℤ → Option Γ) × ℤ) :
    ∀ n ≤ es.length, Reach (simulator ntm)
      (simCfg (some (.undoMove i)) ip (transcriptTape es) ((n : ℤ) - 1)
        (liftTape (undo ((es.map (·.tapeOp i)).drop n) R).1)
        (undo ((es.map (·.tapeOp i)).drop n) R).2 out)
      (simCfg (nextTape (i.val + 1)) ip (transcriptTape es) 0
        (liftTape (undo (es.map (·.tapeOp i)) R).1) (undo (es.map (·.tapeOp i)) R).2 out)
      (2 * n + 1)
  | 0, _ => by
    have h := step_tapeAction (ntm := ntm) (p := .undoMove i) (ip := ip)
      (T := transcriptTape es) (tp := -1) (Z := liftTape (undo (es.map (·.tapeOp i)) R).1)
      (zp := (undo (es.map (·.tapeOp i)) R).2) (out := out) (tw := none) (tm := 1) (zw := none)
      (zm := 0) (nx := nextTape (i.val + 1))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, transcriptTape_neg_one])
    exact Reach.single (by simpa [writeAt] using h)
  | n + 1, hn => by
    set ops := es.map (·.tapeOp i) with hops
    have hnl : n < es.length := by omega
    have hno : n < ops.length := by simpa [hops] using hnl
    have hT : transcriptTape es (n : ℤ) = some (.inr es[n]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem hnl]
    have hdrop : ops.drop n = ops[n] :: ops.drop (n + 1) := List.drop_eq_getElem_cons hno
    set s := undo (ops.drop (n + 1)) R with hs
    have h1 := step_tapeAction (ntm := ntm) (p := .undoMove i) (ip := ip)
      (T := transcriptTape es) (tp := n) (Z := liftTape s.1) (zp := s.2) (out := out)
      (tw := none) (tm := 0) (zw := none) (zm := -(es[n].action.workTapes i).2)
      (nx := some (.undoWrite i))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    have h2 := step_tapeAction (ntm := ntm) (p := .undoWrite i) (ip := ip)
      (T := transcriptTape es) (tp := n) (Z := liftTape s.1)
      (zp := s.2 + ((-(es[n].action.workTapes i).2 : SignType) : ℤ)) (out := out)
      (tw := none) (tm := -1) (zw := some ((es[n].reads i).map .inl)) (zm := 0)
      (nx := some (.undoMove i))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    have h1' : (simulator ntm).Step
        (simCfg (some (.undoMove i)) ip (transcriptTape es) (((n + 1 : ℕ) : ℤ) - 1)
          (liftTape s.1) s.2 out)
        (simCfg (some (.undoWrite i)) ip (transcriptTape es) n (liftTape s.1)
          (s.2 + ((-(es[n].action.workTapes i).2 : SignType) : ℤ)) out) := by
      convert h1 using 2 <;> simp [writeAt]
    refine (Reach.step_trans h1' (Reach.step_trans h2
      (?_ : Reach _ _ _ (2 * n + 1)))).of_eq (by omega)
    have ih := reach_undo es i ip out R n (by omega)
    rw [← hops, hdrop, undo_cons, ← hs] at ih
    convert ih using 2
    · simp [writeAt]
    · simp [sub_eq_add_neg]
    · simp only [writeAt, TapeOp.undo, hops, List.getElem_map, Entry.tapeOp, ← update_liftTape]
      simp [sub_eq_add_neg]
    · simp [TapeOp.undo, hops, Entry.tapeOp, sub_eq_add_neg]

/-! ### All tapes, and the whole run -/

/-- **Verification.** When every tape replays, the replays and undos from tape `j` on take
`3 * L + 2` steps per tape, and the simulator halts. -/
theorem reach_tapes (es : List (Entry k Γ Λ)) (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ))
    (hrep : ∀ i : Fin k, Replays (fun _ => none) 0 (es.map (·.tapeOp i))) :
    ∀ m j, j + m = k → Reach (simulator ntm)
      (simCfg (nextTape j) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
      (simCfg none ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
      (m * (3 * es.length + 2))
  | 0, j, hj => by
    obtain rfl : j = k := by omega
    simpa [nextTape] using Reach.refl (M := simulator ntm) _
  | m + 1, j, hj => by
    have hjk : j < k := by omega
    have hn : nextTape (k := k) (Λ := Λ) j = some (.fwd ⟨j, hjk⟩) := by simp [nextTape, hjk]
    rw [hn]
    have hf := reach_fwd (ntm := ntm) es ⟨j, hjk⟩ ip out (hrep _) es.length 0 (by simp)
    have hu := reach_undo (ntm := ntm) es ⟨j, hjk⟩ ip out
      (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)) es.length le_rfl
    rw [undo_replay (hrep _), List.drop_eq_nil_of_le (by simp), undo_nil] at hu
    have ht := reach_tapes es ip out hrep m (j + 1) (by omega)
    have hf' : Reach (simulator ntm)
        (simCfg (some (.fwd ⟨j, hjk⟩)) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
        (simCfg (some (.undoMove ⟨j, hjk⟩)) ip (transcriptTape es) ((es.length : ℤ) - 1)
          (liftTape (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).1)
          (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).2 out) (es.length + 1) := by
      convert hf using 2 <;> rfl
    have hu' : Reach (simulator ntm)
        (simCfg (some (.undoMove ⟨j, hjk⟩)) ip (transcriptTape es) ((es.length : ℤ) - 1)
          (liftTape (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).1)
          (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).2 out)
        (simCfg (nextTape (j + 1)) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
        (2 * es.length + 1) := by
      convert hu using 2
    refine (hf'.trans (hu'.trans ht)).of_eq ?_
    ring

/-- **Completeness.** A halting run of `ntm`, recorded by a transcript of `L ≥ 1` entries, is
reproduced by the simulator in `(3 * k + 2) * L + 2 * k` steps, ending halted with the same
output under `Sum.inl`. -/
theorem reach_halted {es : List (Entry k Γ Λ)} (hrun : IsRun ntm (ntm.initCfg input) es)
    (hne : es ≠ []) (hhalt : (run (ntm.initCfg input) es).state = none) :
    Reach (simulator ntm) ((simulator ntm).initCfg (input.map Sum.inl))
      (simCfg none (run (ntm.initCfg input) es).inputPos (transcriptTape es) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) es).output.map Sum.inl))
      ((3 * k + 2) * es.length + 2 * k) := by
  obtain ⟨hctrl, hrep⟩ := (isRun_iff _ _).mp hrun
  have hL : 1 ≤ es.length := List.length_pos_iff.mpr hne
  set c := run (ntm.initCfg input) es
  have hg := reach_guess (ntm := ntm) (liftTape fun _ => none) es (ntm.initCfg input) ntm.q₀ []
    rfl hctrl hne hhalt
  have hg' : Reach (simulator ntm) ((simulator ntm).initCfg (input.map Sum.inl))
      (simCfg (some .rewind) c.inputPos (transcriptTape es) (((es.length - 1 : ℕ) : ℤ) - 1)
        (liftTape fun _ => none) 0 (c.output.map Sum.inl)) es.length := by
    rw [initCfg_simulator]
    convert hg using 2 <;> simp
    omega
  have hr := reach_rewind (ntm := ntm) es c.inputPos (liftTape fun _ => none) 0
    (c.output.map Sum.inl) (es.length - 1) (by omega)
  have ht := reach_tapes (ntm := ntm) es c.inputPos (c.output.map Sum.inl) hrep k 0 (by simp)
  refine (hg'.trans (hr.trans ht)).of_eq ?_
  obtain ⟨L, hL'⟩ : ∃ L, es.length = L + 1 := ⟨es.length - 1, by omega⟩
  rw [hL']
  simp only [Nat.add_sub_cancel]
  ring

end Turing.MultiTapeNTM.TapeReduction
