/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeReduction.Invariant
import Mathlib.Tactic.Ring

/-!
# Completeness of the two-tape simulator

A halting run of `ntm` is reproduced by `TapeReduction.simulator ntm`, round by round. A round
that starts from a prefix of `W` entries marks `W` scratch cells, guesses the next `W + 1` entries
(or up to the halting one), erases any marks left, rewinds, and replays and undoes each work tape
on the longer prefix. A full round takes `roundCost k W` steps (`TapeReduction.reach_round`),
and the last one no more (`TapeReduction.reach_last_round`), so the whole run takes at most
`future k L 0 ≤ (12 * k + 12) * L` steps on a run of `L` entries
(`TapeReduction.reach_halted`).
-/

public section

namespace Turing.MultiTapeNTM.TapeReduction

variable {k : ℕ} {Γ Λ : Type*} {input : List Γ} {ntm : MultiTapeNTM k Γ Λ}

/-! ### Steps of the simulator -/

/-- A step of the simulator by an action its relation allows. -/
private lemma step_simCfg {p : Phase k Λ} {ip : Fin (input.length + 2)} {T : ℤ → Option (Sym k Γ Λ)}
    {tp : ℤ} {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ} {out : List (Sym k Γ Λ)}
    {act : Action 2 (Sym k Γ Λ) (Phase k Λ)}
    (h : simTr ntm p (simCfg (some p) ip T tp Z zp out).inputSymbol
      (simCfg (some p) ip T tp Z zp out).workTapeSymbols act) :
    (simulator ntm).Step (simCfg (some p) ip T tp Z zp out)
      (act.apply (simCfg (some p) ip T tp Z zp out)) :=
  ⟨act, h, rfl⟩

/-- A step of the simulator by a tape action its relation allows. -/
private lemma step_tapeAction {p : Phase k Λ} {ip : Fin (input.length + 2)}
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
private theorem reach_rewind (next : Option Λ) (es : List (Entry k Γ Λ))
    (ip : Fin (input.length + 2))
    (Z : ℤ → Option (Sym k Γ Λ)) (zp : ℤ) (out : List (Sym k Γ Λ)) :
    ∀ n ≤ es.length, Reach (simulator ntm)
      (simCfg (some (.rewind next)) ip (transcriptTape es) ((n : ℤ) - 1) Z zp out)
      (simCfg (nextTape next 0) ip (transcriptTape es) 0 Z zp out) (n + 1)
  | 0, _ => by
    have h := step_tapeAction (ntm := ntm) (p := .rewind next) (ip := ip) (T := transcriptTape es)
      (tp := -1) (Z := Z) (zp := zp) (out := out) (tw := none) (tm := 1) (zw := none) (zm := 0)
      (nx := nextTape next 0) (by simp [simTr, transcriptTape_neg_one])
    exact Reach.single (by simpa [writeAt] using h)
  | n + 1, hn => by
    have hT : transcriptTape es (n : ℤ) = some (.inr es[n]) := by
      simp [transcriptTape_natCast, List.getElem?_eq_getElem (show n < es.length by omega)]
    have h := step_tapeAction (ntm := ntm) (p := .rewind next) (ip := ip) (T := transcriptTape es)
      (tp := n) (Z := Z) (zp := zp) (out := out) (tw := none) (tm := -1) (zw := none) (zm := 0)
      (nx := some (.rewind next)) (by simp [simTr, hT])
    refine Reach.step_trans ?_ (reach_rewind next es ip Z zp out n (by omega))
    convert h using 2 <;> simp [writeAt, sub_eq_add_neg]

/-! ### Replaying and undoing one tape -/

/-- **Replay.** Replaying the rest of the projection of a transcript to tape `i`, from cell `j`
of the transcript, takes one step per entry, and one more to turn back onto the last entry. -/
private theorem reach_fwd (next : Option Λ) (es : List (Entry k Γ Λ)) (i : Fin k)
    (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ))
    (hrep : Replays (fun _ => none) 0 (es.map (·.tapeOp i))) :
    ∀ m j, j + m = es.length → Reach (simulator ntm)
      (simCfg (some (.fwd next i)) ip (transcriptTape es) j
        (liftTape (replay ((es.map (·.tapeOp i)).take j) (fun _ => none, 0)).1)
        (replay ((es.map (·.tapeOp i)).take j) (fun _ => none, 0)).2 out)
      (simCfg (some (.undoMove next i)) ip (transcriptTape es) (es.length - 1)
        (liftTape (replay (es.map (·.tapeOp i)) (fun _ => none, 0)).1)
        (replay (es.map (·.tapeOp i)) (fun _ => none, 0)).2 out)
      (m + 1)
  | 0, j, hj => by
    obtain rfl : j = es.length := by omega
    have hT : transcriptTape es (es.length : ℤ) = none := by simp [transcriptTape_natCast]
    have h := step_tapeAction (ntm := ntm) (p := .fwd next i) (ip := ip) (T := transcriptTape es)
      (tp := es.length)
      (Z := liftTape (replay ((es.map (·.tapeOp i)).take es.length) (fun _ => none, 0)).1)
      (zp := (replay ((es.map (·.tapeOp i)).take es.length) (fun _ => none, 0)).2)
      (out := out) (tw := none) (tm := -1) (zw := none) (zm := 0) (nx := some (.undoMove next i))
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
    have h := step_tapeAction (ntm := ntm) (p := .fwd next i) (ip := ip) (T := transcriptTape es)
      (tp := j) (Z := liftTape (replay (ops.take j) (fun _ => none, 0)).1)
      (zp := (replay (ops.take j) (fun _ => none, 0)).2) (out := out) (tw := none) (tm := 1)
      (zw := (es[j].action.workTapes i).1.map (Option.map .inl))
      (zm := (es[j].action.workTapes i).2) (nx := some (.fwd next i))
      (by
        simp only [simTr, simCfg_workTapeSymbols_zero, simCfg_workTapeSymbols_one, hT]
        exact ⟨by simp [liftTape, hread], trivial⟩)
    refine Reach.step_trans ?_ (reach_fwd next es i ip out hrep m (j + 1) (by omega))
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
private theorem reach_undo (next : Option Λ) (es : List (Entry k Γ Λ)) (i : Fin k)
    (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ)) (R : (ℤ → Option Γ) × ℤ) :
    ∀ n ≤ es.length, Reach (simulator ntm)
      (simCfg (some (.undoMove next i)) ip (transcriptTape es) ((n : ℤ) - 1)
        (liftTape (undo ((es.map (·.tapeOp i)).drop n) R).1)
        (undo ((es.map (·.tapeOp i)).drop n) R).2 out)
      (simCfg (nextTape next (i.val + 1)) ip (transcriptTape es) 0
        (liftTape (undo (es.map (·.tapeOp i)) R).1) (undo (es.map (·.tapeOp i)) R).2 out)
      (2 * n + 1)
  | 0, _ => by
    have h := step_tapeAction (ntm := ntm) (p := .undoMove next i) (ip := ip)
      (T := transcriptTape es) (tp := -1) (Z := liftTape (undo (es.map (·.tapeOp i)) R).1)
      (zp := (undo (es.map (·.tapeOp i)) R).2) (out := out) (tw := none) (tm := 1) (zw := none)
      (zm := 0) (nx := nextTape next (i.val + 1))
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
    have h1 := step_tapeAction (ntm := ntm) (p := .undoMove next i) (ip := ip)
      (T := transcriptTape es) (tp := n) (Z := liftTape s.1) (zp := s.2) (out := out)
      (tw := none) (tm := 0) (zw := none) (zm := -(es[n].action.workTapes i).2)
      (nx := some (.undoWrite next i))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    have h2 := step_tapeAction (ntm := ntm) (p := .undoWrite next i) (ip := ip)
      (T := transcriptTape es) (tp := n) (Z := liftTape s.1)
      (zp := s.2 + ((-(es[n].action.workTapes i).2 : SignType) : ℤ)) (out := out)
      (tw := none) (tm := -1) (zw := some ((es[n].reads i).map .inl)) (zm := 0)
      (nx := some (.undoMove next i))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    have h1' : (simulator ntm).Step
        (simCfg (some (.undoMove next i)) ip (transcriptTape es) (((n + 1 : ℕ) : ℤ) - 1)
          (liftTape s.1) s.2 out)
        (simCfg (some (.undoWrite next i)) ip (transcriptTape es) n (liftTape s.1)
          (s.2 + ((-(es[n].action.workTapes i).2 : SignType) : ℤ)) out) := by
      convert h1 using 2 <;> simp [writeAt]
    refine (Reach.step_trans h1' (Reach.step_trans h2
      (?_ : Reach _ _ _ (2 * n + 1)))).of_eq (by omega)
    have ih := reach_undo next es i ip out R n (by omega)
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
private theorem reach_tapes (next : Option Λ) (es : List (Entry k Γ Λ))
    (ip : Fin (input.length + 2))
    (out : List (Sym k Γ Λ))
    (hrep : ∀ i : Fin k, Replays (fun _ => none) 0 (es.map (·.tapeOp i))) :
    ∀ m j, j + m = k → Reach (simulator ntm)
      (simCfg (nextTape next j) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
      (simCfg (next.map .resume) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
      (m * (3 * es.length + 2))
  | 0, j, hj => by
    obtain rfl : j = k := by omega
    simpa [nextTape] using Reach.refl (M := simulator ntm) _
  | m + 1, j, hj => by
    have hjk : j < k := by omega
    have hn : nextTape (k := k) next j = some (.fwd next ⟨j, hjk⟩) := by simp [nextTape, hjk]
    rw [hn]
    have hf := reach_fwd (ntm := ntm) next es ⟨j, hjk⟩ ip out (hrep _) es.length 0 (by simp)
    have hu := reach_undo (ntm := ntm) next es ⟨j, hjk⟩ ip out
      (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)) es.length le_rfl
    rw [undo_replay (hrep _), List.drop_eq_nil_of_le (by simp), undo_nil] at hu
    have ht := reach_tapes next es ip out hrep m (j + 1) (by omega)
    have hf' : Reach (simulator ntm)
        (simCfg (some (.fwd next ⟨j, hjk⟩)) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
        (simCfg (some (.undoMove next ⟨j, hjk⟩)) ip (transcriptTape es) ((es.length : ℤ) - 1)
          (liftTape (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).1)
          (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).2 out) (es.length + 1) := by
      convert hf using 2 <;> rfl
    have hu' : Reach (simulator ntm)
        (simCfg (some (.undoMove next ⟨j, hjk⟩)) ip (transcriptTape es) ((es.length : ℤ) - 1)
          (liftTape (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).1)
          (replay (es.map (·.tapeOp ⟨j, hjk⟩)) (fun _ => none, 0)).2 out)
        (simCfg (nextTape next (j + 1)) ip (transcriptTape es) 0 (liftTape fun _ => none) 0 out)
        (2 * es.length + 1) := by
      convert hu using 2
    refine (hf'.trans (hu'.trans ht)).of_eq ?_
    ring

/-! ### A halting run, prefix by prefix -/

private lemma run_take_succ (c : Cfg k Γ Λ input) {l : List (Entry k Γ Λ)} {m : ℕ}
    (hm : m < l.length) :
    run c (l.take (m + 1)) = l[m].action.apply (run c (l.take m)) := by
  rw [List.take_succ_eq_append_getElem hm, run_append]
  rfl

/-- Each entry of a transcript whose control checks is a transition from the state reached by
the entries before it. -/
private lemma controlOK_at {c : Cfg k Γ Λ input} {l : List (Entry k Γ Λ)}
    (hctrl : ControlOK ntm c l)
    {m : ℕ} (hm : m < l.length) :
    ∃ q, (run c (l.take m)).state = some q ∧
      ntm.Tr q (run c (l.take m)).inputSymbol l[m].reads l[m].action := by
  have h := (controlOK_append c (l.take m) (l.drop m)).mp (by rwa [List.take_append_drop])
  rw [List.drop_eq_getElem_cons hm] at h
  exact h.2.1

/-- The tapes of a prefix of a transcript replay when those of the transcript do. -/
private lemma replays_take {l : List (Entry k Γ Λ)}
    (hrep : ∀ i, Replays (fun _ => none) 0 (tapeOps l i))
    (m : ℕ) (i : Fin k) : Replays (fun _ => none) 0 (tapeOps (l.take m) i) := by
  have h := hrep i
  rw [← List.take_append_drop m (tapeOps l i)] at h
  simpa [tapeOps, List.map_take] using ((replays_append _ _).mp h).1

private lemma transcriptTape_nil :
    transcriptTape ([] : List (Entry k Γ Λ)) = liftTape fun _ => none := by
  funext z
  simp [transcriptTape, liftTape]

/-! ### Resuming, guessing, and erasing marks -/

/-- **Resume.** Scanning a transcript of `W` entries from cell `j` marks the scratch cells up to
`W`, in one step per entry and one more on the blank after it. -/
private theorem reach_resume (l : List (Entry k Γ Λ)) (W : ℕ) (hW : W ≤ l.length) (q : Λ)
    (ip : Fin (input.length + 2)) (out : List (Sym k Γ Λ)) :
    ∀ m j, j + m = W → Reach (simulator ntm)
      (simCfg (some (.resume q)) ip (transcriptTape (l.take W)) j (transcriptTape (l.take j)) j
        out)
      (simCfg (some (.guess q true)) ip (transcriptTape (l.take W)) W (transcriptTape (l.take W))
        W out)
      (m + 1)
  | 0, j, hj => by
    obtain rfl : j = W := by omega
    have hT : transcriptTape (l.take j) (j : ℤ) = none := by
      simp [transcriptTape_natCast]
    have h := step_tapeAction (ntm := ntm) (p := .resume q) (ip := ip)
      (T := transcriptTape (l.take j)) (tp := j) (Z := transcriptTape (l.take j)) (zp := j)
      (out := out) (tw := none) (tm := 0) (zw := none) (zm := 0) (nx := some (.guess q true))
      (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    exact Reach.single (by simpa [writeAt] using h)
  | m + 1, j, hj => by
    have hjl : j < l.length := by omega
    have hT : transcriptTape (l.take W) (j : ℤ) = some (.inr l[j]) := by
      simp [transcriptTape_natCast, show j < W by omega, List.getElem?_eq_getElem hjl]
    have h := step_tapeAction (ntm := ntm) (p := .resume q) (ip := ip)
      (T := transcriptTape (l.take W)) (tp := j) (Z := transcriptTape (l.take j)) (zp := j)
      (out := out) (tw := none) (tm := 1) (zw := some (some (.inr l[j]))) (zm := 1)
      (nx := some (.resume q)) (by simp only [simTr, simCfg_workTapeSymbols_zero, hT])
    refine Reach.step_trans ?_ (reach_resume l W hW q ip out m (j + 1) (by omega))
    convert h using 2
    · simp [writeAt]
    · simp
    · simp only [writeAt]
      rw [update_transcriptTape_take hjl]
    · simp

/-- One guessing step, for the next entry of a transcript whose control checks. -/
private lemma step_guess {l : List (Entry k Γ Λ)} (hctrl : ControlOK ntm (ntm.initCfg input) l)
    {m : ℕ}
    (hm : m < l.length) {q : Λ} (hq : (run (ntm.initCfg input) (l.take m)).state = some q)
    {first : Bool} {Z : ℤ → Option (Sym k Γ Λ)} {zp : ℤ} (hread : first = true ∨ (Z zp).isSome) :
    (simulator ntm).Step
      (simCfg (some (.guess q first)) (run (ntm.initCfg input) (l.take m)).inputPos
        (transcriptTape (l.take m)) m Z zp
        ((run (ntm.initCfg input) (l.take m)).output.map Sum.inl))
      (simCfg (some ((run (ntm.initCfg input) (l.take (m + 1))).state.elim (.check none)
          (.guess · false)))
        (run (ntm.initCfg input) (l.take (m + 1))).inputPos (transcriptTape (l.take (m + 1)))
        ((m + 1 : ℕ) : ℤ) (Function.update Z zp none) (zp - 1)
        ((run (ntm.initCfg input) (l.take (m + 1))).output.map Sum.inl)) := by
  obtain ⟨q', hq', htr⟩ := controlOK_at hctrl hm
  obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
  have htr' : ntm.Tr q' ((simCfg (input := input) (some (.guess q' first))
      (run (ntm.initCfg input) (l.take m)).inputPos (transcriptTape (l.take m)) m Z zp
      ((run (ntm.initCfg input) (l.take m)).output.map Sum.inl)).inputSymbol.bind Sum.getLeft?)
      l[m].reads l[m].action := by
    rw [inputSymbol_simCfg _ _ _ _ _ _ _ (run (ntm.initCfg input) (l.take m)) rfl,
      bind_getLeft_map_inl]
    exact htr
  have hstep := step_simCfg (ntm := ntm) (act := guessAction l[m]) (p := .guess q' first)
    (ip := (run (ntm.initCfg input) (l.take m)).inputPos) (T := transcriptTape (l.take m))
    (tp := m) (Z := Z) (zp := zp)
    (out := (run (ntm.initCfg input) (l.take m)).output.map Sum.inl) (by
      rcases hread with rfl | hZ
      · simp only [simTr]
        exact ⟨l[m], htr', rfl⟩
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hZ
        cases first <;> simp only [simTr, simCfg_workTapeSymbols_one, hs] <;>
          exact ⟨l[m], htr', rfl⟩)
  rw [guessAction_apply, update_transcriptTape_take hm] at hstep
  rw [run_take_succ _ hm]
  convert hstep using 2 <;> simp [Action.apply, toList_map_inl]

/-- **Guessing.** After the first guess of a round, each guess uses up a mark, one step each. -/
private theorem reach_guesses {l : List (Entry k Γ Λ)}
    (hctrl : ControlOK ntm (ntm.initCfg input) l) :
    ∀ g m z : ℕ, m + g ≤ l.length → g ≤ z → z ≤ l.length → Reach (simulator ntm)
      (simCfg (some ((run (ntm.initCfg input) (l.take m)).state.elim (.check none)
          (.guess · false)))
        (run (ntm.initCfg input) (l.take m)).inputPos (transcriptTape (l.take m)) m
        (transcriptTape (l.take z)) ((z : ℤ) - 1)
        ((run (ntm.initCfg input) (l.take m)).output.map Sum.inl))
      (simCfg (some ((run (ntm.initCfg input) (l.take (m + g))).state.elim (.check none)
          (.guess · false)))
        (run (ntm.initCfg input) (l.take (m + g))).inputPos (transcriptTape (l.take (m + g)))
        ((m + g : ℕ) : ℤ) (transcriptTape (l.take (z - g))) (((z - g : ℕ) : ℤ) - 1)
        ((run (ntm.initCfg input) (l.take (m + g))).output.map Sum.inl))
      g
  | 0, m, z, _, _, _ => by simpa using Reach.refl _
  | g + 1, m, z, hm, hg, hz => by
    have hml : m < l.length := by omega
    obtain ⟨q, hq, -⟩ := controlOK_at hctrl hml
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have hz' : ((z' + 1 : ℕ) : ℤ) - 1 = (z' : ℤ) := by push_cast; ring
    have hread : (transcriptTape (l.take (z' + 1)) (z' : ℤ)).isSome := by
      rw [transcriptTape_natCast]
      simp [show z' < l.length by omega]
    have hstep := step_guess hctrl hml hq (first := false) (Or.inr hread)
    rw [update_transcriptTape_take_succ] at hstep
    have ih := reach_guesses hctrl g (m + 1) z' (by omega) (by omega) (by omega)
    rw [hq, Option.elim_some, hz', show m + (g + 1) = m + 1 + g by omega,
      show z' + 1 - (g + 1) = z' - g by omega]
    exact Reach.step_trans hstep ih

/-- **Erasing marks.** After a halting guess, the marks left are erased, one step each. -/
private theorem reach_drain (l : List (Entry k Γ Λ)) (next : Option Λ) (ip : Fin (input.length + 2))
    (T : ℤ → Option (Sym k Γ Λ)) (tp : ℤ) (out : List (Sym k Γ Λ)) :
    ∀ z ≤ l.length, Reach (simulator ntm)
      (simCfg (some (.check next)) ip T tp (transcriptTape (l.take z)) ((z : ℤ) - 1) out)
      (simCfg (some (.check next)) ip T tp (transcriptTape []) (-1) out) z
  | 0, _ => by simpa using Reach.refl _
  | z + 1, hz => by
    have hZ : transcriptTape (l.take (z + 1)) ((z + 1 : ℕ) - 1 : ℤ) = some (.inr l[z]) := by
      rw [show ((z + 1 : ℕ) : ℤ) - 1 = (z : ℤ) by push_cast; ring, transcriptTape_natCast]
      simp [List.getElem?_eq_getElem (show z < l.length by omega)]
    have h := step_tapeAction (ntm := ntm) (p := .check next) (ip := ip) (T := T) (tp := tp)
      (Z := transcriptTape (l.take (z + 1))) (zp := ((z + 1 : ℕ) : ℤ) - 1) (out := out)
      (tw := none) (tm := 0) (zw := some none) (zm := -1) (nx := some (.check next))
      (by simp only [simTr, simCfg_workTapeSymbols_one, hZ])
    have hz'' : ((z + 1 : ℕ) : ℤ) - 1 = (z : ℤ) := by push_cast; ring
    simp only [writeAt, SignType.coe_zero, add_zero, SignType.coe_neg_one, hz'',
      update_transcriptTape_take_succ, ← sub_eq_add_neg] at h
    rw [hz'']
    exact Reach.step_trans h (reach_drain l next ip T tp out z (by omega))

/-! ### Rounds -/

/-- **A full round.** From the start of a round on a prefix of `W` entries of a halting run, with
`2 * W + 1` entries still short of the end, the simulator starts the next round on the prefix of
`2 * W + 1` entries, in `roundCost k W` steps. -/
theorem reach_round {l : List (Entry k Γ Λ)} (hrun : IsRun ntm (ntm.initCfg input) l) {W : ℕ}
    (hW : 2 * W + 1 < l.length) : Reach (simulator ntm)
      (simCfg ((run (ntm.initCfg input) (l.take W)).state.map .resume)
        (run (ntm.initCfg input) (l.take W)).inputPos (transcriptTape (l.take W)) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) (l.take W)).output.map Sum.inl))
      (simCfg ((run (ntm.initCfg input) (l.take (2 * W + 1))).state.map .resume)
        (run (ntm.initCfg input) (l.take (2 * W + 1))).inputPos
        (transcriptTape (l.take (2 * W + 1))) 0 (liftTape fun _ => none) 0
        ((run (ntm.initCfg input) (l.take (2 * W + 1))).output.map Sum.inl))
      (roundCost k W) := by
  have hWl : W < l.length := by omega
  obtain ⟨hctrl, hrepl⟩ := (isRun_iff _ _).mp hrun
  obtain ⟨q, hq, -⟩ := controlOK_at hctrl hWl
  obtain ⟨q', hq', -⟩ := controlOK_at hctrl hW
  have hlen : (l.take (2 * W + 1)).length = 2 * W + 1 := by simp; omega
  rw [hq, hq', Option.map_some, Option.map_some]
  -- resume, then the first guess
  have h1 := reach_resume (ntm := ntm) l W hWl.le q (run (ntm.initCfg input) (l.take W)).inputPos
    ((run (ntm.initCfg input) (l.take W)).output.map Sum.inl) W 0 (by simp)
  simp only [List.take_zero, transcriptTape_nil, Nat.cast_zero] at h1
  have h2 := step_guess hctrl hWl hq (first := true) (Z := transcriptTape (l.take W)) (zp := W)
    (Or.inl rfl)
  rw [update_transcriptTape_take_self] at h2
  -- the other guesses
  have h3 := reach_guesses hctrl W (W + 1) W (by omega) le_rfl (by omega)
  rw [show W + 1 + W = 2 * W + 1 by omega, Nat.sub_self, List.take_zero, transcriptTape_nil,
    hq', Option.elim_some] at h3
  simp only [Nat.cast_zero, zero_sub] at h3
  -- the marks are used up: check, rewind and verify
  set ip' := (run (ntm.initCfg input) (l.take (2 * W + 1))).inputPos
  set out' := (run (ntm.initCfg input) (l.take (2 * W + 1))).output.map Sum.inl
  have h4 := step_tapeAction (ntm := ntm) (p := .guess q' false) (ip := ip')
    (T := transcriptTape (l.take (2 * W + 1))) (tp := ((2 * W + 1 : ℕ) : ℤ))
    (Z := liftTape fun _ => none) (zp := -1) (out := out') (tw := none) (tm := 0) (zw := none)
    (zm := 0) (nx := some (.check (some q'))) (by simp [simTr, liftTape])
  have h5 := step_tapeAction (ntm := ntm) (p := .check (some q')) (ip := ip')
    (T := transcriptTape (l.take (2 * W + 1))) (tp := ((2 * W + 1 : ℕ) : ℤ))
    (Z := liftTape fun _ => none) (zp := -1) (out := out') (tw := none) (tm := -1) (zw := none)
    (zm := 1) (nx := some (.rewind (some q'))) (by simp [simTr, liftTape])
  simp only [writeAt_none, SignType.coe_zero, add_zero, SignType.coe_neg_one, SignType.coe_one,
    neg_add_cancel, ← sub_eq_add_neg] at h4 h5
  have h6 := reach_rewind (ntm := ntm) (some q') (l.take (2 * W + 1)) ip'
    (liftTape fun _ => none) 0 out' (2 * W + 1) hlen.ge
  have h7 := reach_tapes (ntm := ntm) (some q') (l.take (2 * W + 1)) ip' out'
    (replays_take hrepl (2 * W + 1)) k 0 (by simp)
  rw [hlen] at h7
  refine (h1.trans (Reach.step_trans h2 (h3.trans (Reach.step_trans h4
    (Reach.step_trans h5 (h6.trans h7)))))).of_eq ?_
  unfold roundCost verCost
  ring

/-- **The last round.** From the start of a round on a prefix of `W` entries of a halting run of
at most `2 * W + 1` entries, the simulator halts in `2 * W + 3 + verCost k L` steps. -/
theorem reach_last_round {l : List (Entry k Γ Λ)} (hrun : IsRun ntm (ntm.initCfg input) l)
    (hhalt : (run (ntm.initCfg input) l).state = none) {W : ℕ} (hW : W < l.length)
    (hW' : l.length ≤ 2 * W + 1) : Reach (simulator ntm)
      (simCfg ((run (ntm.initCfg input) (l.take W)).state.map .resume)
        (run (ntm.initCfg input) (l.take W)).inputPos (transcriptTape (l.take W)) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) (l.take W)).output.map Sum.inl))
      (simCfg none (run (ntm.initCfg input) l).inputPos (transcriptTape l) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) l).output.map Sum.inl))
      (2 * W + 3 + verCost k l.length) := by
  obtain ⟨hctrl, hrepl⟩ := (isRun_iff _ _).mp hrun
  obtain ⟨q, hq, -⟩ := controlOK_at hctrl hW
  have htake : l.take l.length = l := List.take_length
  rw [hq, Option.map_some]
  -- resume, then the first guess
  have h1 := reach_resume (ntm := ntm) l W hW.le q (run (ntm.initCfg input) (l.take W)).inputPos
    ((run (ntm.initCfg input) (l.take W)).output.map Sum.inl) W 0 (by simp)
  simp only [List.take_zero, transcriptTape_nil, Nat.cast_zero] at h1
  have h2 := step_guess hctrl hW hq (first := true) (Z := transcriptTape (l.take W)) (zp := W)
    (Or.inl rfl)
  rw [update_transcriptTape_take_self] at h2
  -- the other guesses, up to the halting entry
  have h3 := reach_guesses hctrl (l.length - W - 1) (W + 1) W (by omega) (by omega) (by omega)
  rw [show W + 1 + (l.length - W - 1) = l.length by omega, htake, hhalt, Option.elim_none,
    show W - (l.length - W - 1) = 2 * W + 1 - l.length by omega] at h3
  -- erase the marks left, then rewind and verify
  set ip' := (run (ntm.initCfg input) l).inputPos
  set out' := (run (ntm.initCfg input) l).output.map Sum.inl
  have hd := reach_drain (ntm := ntm) l none ip' (transcriptTape l) l.length out'
    (2 * W + 1 - l.length) (by omega)
  rw [transcriptTape_nil] at hd
  have h5 := step_tapeAction (ntm := ntm) (p := .check none) (ip := ip')
    (T := transcriptTape l) (tp := (l.length : ℤ)) (Z := liftTape fun _ => none) (zp := -1)
    (out := out') (tw := none) (tm := -1) (zw := none) (zm := 1) (nx := some (.rewind none))
    (by simp [simTr, liftTape])
  simp only [writeAt_none, SignType.coe_neg_one, SignType.coe_one, neg_add_cancel,
    ← sub_eq_add_neg] at h5
  have h6 := reach_rewind (ntm := ntm) none l ip' (liftTape fun _ => none) 0 out' l.length le_rfl
  have h7 := reach_tapes (ntm := ntm) none l ip' out' hrepl k 0 (by simp)
  refine (h1.trans (Reach.step_trans h2 (h3.trans (hd.trans
    (Reach.step_trans h5 (h6.trans h7)))))).of_eq ?_
  unfold verCost
  omega


/-! ### The whole run -/

/-- **All rounds.** From the start of a round on a prefix of `W` entries of a halting run of `L`
entries, the simulator halts within `future k L W` steps. -/
private theorem reach_halted_from {l : List (Entry k Γ Λ)} (hrun : IsRun ntm (ntm.initCfg input) l)
    (hhalt : (run (ntm.initCfg input) l).state = none) (W : ℕ) (hW : W < l.length) :
    ∃ n ≤ future k l.length W, Reach (simulator ntm)
      (simCfg ((run (ntm.initCfg input) (l.take W)).state.map .resume)
        (run (ntm.initCfg input) (l.take W)).inputPos (transcriptTape (l.take W)) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) (l.take W)).output.map Sum.inl))
      (simCfg none (run (ntm.initCfg input) l).inputPos (transcriptTape l) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) l).output.map Sum.inl)) n := by
  rw [future_of_lt hW]
  by_cases h : 2 * W + 1 < l.length
  · obtain ⟨n, hn, hr⟩ := reach_halted_from hrun hhalt (2 * W + 1) h
    exact ⟨roundCost k W + n, by omega, (reach_round hrun h).trans hr⟩
  · refine ⟨_, ?_, reach_last_round hrun hhalt hW (by omega)⟩
    have := verCost_mono (k := k) (show l.length ≤ 2 * W + 1 by omega)
    unfold roundCost
    omega
termination_by l.length - W

/-- **Completeness.** A halting run of `ntm`, recorded by a transcript of `L ≥ 1` entries, is
reproduced by the simulator in at most `(12 * k + 12) * L` steps, ending halted with the same
output under `Sum.inl`. -/
theorem reach_halted {es : List (Entry k Γ Λ)} (hrun : IsRun ntm (ntm.initCfg input) es)
    (hne : es ≠ []) (hhalt : (run (ntm.initCfg input) es).state = none) :
    ∃ n ≤ (12 * k + 12) * es.length, Reach (simulator ntm)
      ((simulator ntm).initCfg (input.map Sum.inl))
      (simCfg none (run (ntm.initCfg input) es).inputPos (transcriptTape es) 0
        (liftTape fun _ => none) 0 ((run (ntm.initCfg input) es).output.map Sum.inl)) n := by
  have hL : 0 < es.length := List.length_pos_iff.mpr hne
  obtain ⟨n, hn, hr⟩ := reach_halted_from hrun hhalt 0 hL
  have hf := future_le (k := k) es.length 0
  have hb : (6 * k + 6) * (2 * es.length - (0 + 1)) ≤ (12 * k + 12) * es.length :=
    calc _ ≤ (6 * k + 6) * (2 * es.length) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine ⟨n, by omega, ?_⟩
  rw [initCfg_simulator]
  convert hr using 2 <;> simp [initCfg]

end Turing.MultiTapeNTM.TapeReduction
