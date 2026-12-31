module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic
public import Mettapedia.GSLT.Coordination.Deeds

/-!
# Hearing every warning in time, or always going on

A worker decides again and again. While it decides, something may come. A rule then lets the decision
run, or gives it back so that the worker reads first. Reading is a decision of its own: that is the
cost to be limited. So the rule sees what was read before, and of the new only a **mark**, what can be
seen of it without reading: that a message came, that a file has changed. A warning that was read and
not followed is no fault of the rule: the worker decided so.

Anything may come at any time here. Where a peer has to stand still after its first word, the
substitution below is no possible course any more, and one pause for each peer hears them all
(`first_word_heard`, `asks_le`). Nor is anything said of rules that toss a coin.

* `overtaken`, `limit_overtakes`: if a courtesy and a warning carry the same mark, every rule that
  goes on among courtesies runs over some warning, one with a limit of `B` pauses after at most `B`.
  The same holds with more to choose from: whatever is chosen has to be good in both cases.
* `apart_of_hears`, `hears_of_apart`: so a rule that never runs over a warning and still goes on among
  courtesies exists exactly if the mark tells the two apart. No budget of pauses takes its place.
* `quiet_goes_on`, `waiting_never_ends`: a rule that is held only by what came goes on when a peer
  has died. One that is held by what is still to come does not.
* `first_word_heard`, `one_account_misses`: with an account for each source the first word of each is
  heard in time. With one account for all, one speaker's courtesy uses up the pause of the other.
* `nothing_lost`, `lost_between`: if what a write replaces is kept in the same step, nobody has to be
  held. Kept in a step of its own it can be lost.
* `asks_le`: who stands still until it is answered can always be heard: it holds the worker once for
  each answer it gets, and once more.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Coordination.HearOrGoOn

section Marks
variable {News Mark Act : Type*} (mark : News → Mark) (rule : List News → Mark → Act)

/-- What is done at decision `n`, if `s k` comes during decision `k`: whatever came before was read. -/
def choice (s : ℕ → News) (n : ℕ) : Act := rule ((List.range n).map s) (mark (s n))

variable {mark rule}

/-- What cannot be told apart without reading is treated alike, whatever else came, and whatever
there is to choose from. -/
theorem overtaken {s : ℕ → News} {warning : News} {n : ℕ} (alike : mark warning = mark (s n)) :
    choice mark rule (Function.update s n warning) n = choice mark rule s n := by
  have before : (List.range n).map (Function.update s n warning) = (List.range n).map s :=
    List.map_congr_left fun i hi => Function.update_of_ne (List.mem_range.1 hi).ne _ _
  unfold choice
  rw [before, Function.update_self, alike]

/-- Whoever pauses at most `B` times in a row runs over a warning that comes after at most `B`
courtesies, if each courtesy of the stream `s` looks like some warning. -/
theorem limit_overtakes {goes : Act → Prop} {Warning : News → Prop} {s : ℕ → News} {B : ℕ}
    (alike : ∀ n, ∃ w, Warning w ∧ mark w = mark (s n))
    (limit : ∃ n ≤ B, goes (choice mark rule s n)) :
    ∃ n ≤ B, ∃ w, Warning w ∧ goes (choice mark rule (Function.update s n w) n) := by
  obtain ⟨n, hn, h⟩ := limit
  obtain ⟨w, hw, same⟩ := alike n
  exact ⟨n, hn, w, hw, by rw [overtaken same]; exact h⟩

/-- If a rule runs over no warning, and each courtesy that comes again and again lets it run at last,
then every warning has a mark that no courtesy has. -/
theorem apart_of_hears {Warning Courtesy : News → Prop} {rule : List News → Mark → Bool}
    (hears : ∀ s n, Warning (s n) → choice mark rule s n = false)
    (goes : ∀ c, Courtesy c → ∃ n, choice mark rule (fun _ => c) n = true) :
    ∀ w c, Warning w → Courtesy c → mark w ≠ mark c := by
  intro w c hw hc alike
  obtain ⟨n, h⟩ := goes c hc
  have late := overtaken (rule := rule) (s := fun _ => c) (n := n) alike
  rw [h, hears _ n (by rw [Function.update_self]; exact hw)] at late
  exact Bool.false_ne_true late

/-- And if every warning has such a mark, a rule that sees only the mark runs over none and is never
held by a courtesy, whatever comes in between. -/
theorem hears_of_apart {Warning Courtesy : News → Prop}
    (apart : ∀ w c, Warning w → Courtesy c → mark w ≠ mark c) :
    ∃ rule : Mark → Bool, (∀ s n, Warning (s n) → choice mark (fun _ => rule) s n = false) ∧
      ∀ s n, Courtesy (s n) → choice mark (fun _ => rule) s n = true := by
  classical
  refine ⟨fun m => decide (∃ c, Courtesy c ∧ mark c = m), fun s n hw => ?_, fun s n hc => ?_⟩
  · exact decide_eq_false fun ⟨c, hc, same⟩ => apart _ c hw hc same.symm
  · exact decide_eq_true ⟨_, hc, rfl⟩

/-- Held only by what came: then nobody is held by a peer that has died, for it says nothing. -/
theorem quiet_goes_on {rule : List News → Mark → Bool} {silence : News} (quiet : ∀ read, rule read (mark silence) = true)
    {s : ℕ → News} {n : ℕ} (died : ∀ k ≥ n, s k = silence) : ∀ k ≥ n, choice mark rule s k = true := by
  intro k hk
  unfold choice
  rw [died k hk]
  exact quiet _

/-- Held until a result is there that was announced: if whoever announced it died, for ever. -/
theorem waiting_never_ends {rule : List News → Mark → Bool} {announced result silence : News} (ne : announced ≠ result)
    (ne' : silence ≠ result)
    (waits : ∀ read m, announced ∈ read → result ∉ read → rule read m = false)
    {s : ℕ → News} (first : s 0 = announced) (died : ∀ k ≥ 1, s k = silence) :
    ∀ n ≥ 1, choice mark rule s n = false := by
  intro n hn
  refine waits _ _ (List.mem_map.2 ⟨0, List.mem_range.2 hn, first⟩) fun h => ?_
  obtain ⟨i, -, hi⟩ := List.mem_map.1 h
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · exact ne (first.symm.trans hi)
  · exact ne' ((died i pos).symm.trans hi)

end Marks

section Accounts
open Deeds
variable {Kind : Type*} [Fintype Kind] (most : Kind → ℕ) (change : ℕ → Prop) [DecidablePred change]
  (news : ℕ → Kind → Prop) [∀ n k, Decidable (news n k)]

/-- With an account for each source, the first word of each since the worker's last deed gives the
decision back. By `Deeds.le_of_falls` the worker still goes on: the accounts add up. -/
theorem first_word_heard {n : ℕ} {k : Kind} (new : news n k)
    (first : told most change news n k = 0) (account : 0 < most k) : Falls most change news n :=
  Or.inr ⟨k, new, first ▸ account⟩

/-- One account for all, one pause: whoever speaks second is run over. -/
theorem one_account_misses :
    Falls (fun _ : Unit => 1) (fun _ => False) (fun _ _ => True) 0 ∧
    ¬ Falls (fun _ : Unit => 1) (fun _ => False) (fun _ _ => True) 1 :=
  ⟨not_not.1 fun h => absurd ((Controls.turns_in_talk 1 0).1 h) (by decide),
    (Controls.turns_in_talk 1 1).2 rfl⟩

end Accounts

section Keeping
variable {Content : Type*}

/-- What stands in a file, and what was kept of it, after writes by anybody. -/
def write (f : Content × List Content) (c : Content) : Content × List Content := (c, f.1 :: f.2)

/-- If what a write replaces is kept, whatever stood there once is there or was kept. -/
theorem nothing_lost (f : Content × List Content) (cs : List Content) :
    ∀ c ∈ f.1 :: f.2 ++ cs, c = (cs.foldl write f).1 ∨ c ∈ (cs.foldl write f).2 := by
  induction cs generalizing f with
  | nil => intro c hc; simpa using hc
  | cons d ds ih =>
    intro c hc
    refine ih (write f d) c ?_
    simp only [write, List.cons_append, List.mem_cons, List.mem_append] at hc ⊢
    tauto

/-- Keeping and writing as two steps, between which somebody else may come. -/
inductive Half (Content : Type*)
  | keep
  | put (c : Content)

@[inherit_doc Half] def half (f : Content × List Content) : Half Content → Content × List Content
  | .keep => (f.1, f.1 :: f.2)
  | .put c => (c, f.2)

/-- With nobody between them the two steps are `write`. -/
theorem half_write (f : Content × List Content) (c : Content) :
    [.keep, .put c].foldl half f = write f c := rfl

/-- Two writers who both keep before they write, one coming between the steps of the other: what the
first wrote is neither there nor kept. So keeping has to be one step with the write. -/
theorem lost_between (a b c : Content) (first : b ≠ a) (last : b ≠ c) :
    let f := [.keep, .keep, .put b, .put c].foldl half (a, [])
    b ≠ f.1 ∧ b ∉ f.2 := by
  simp [half, first, last]

/-- Without keeping, a second write leaves no trace of the first. -/
theorem lost_without_keeping (a b c : Content) (h : b ≠ c) : [b, c].foldl (fun _ d => d) a ≠ b :=
  fun e => h e.symm

end Keeping

section Asking
variable {Peer : Type*} [DecidableEq Peer]

/-- `ask p`: a peer asks and stands still. `answer p`: the worker answers it. -/
inductive Event (Peer : Type*)
  | ask (p : Peer)
  | answer (p : Peer)

/-- Who stands still asks nothing: `Run open es` are the courses of events that keep to that. -/
def Run : Finset Peer → List (Event Peer) → Prop
  | _, [] => True
  | o, .ask p :: es => p ∉ o ∧ Run (insert p o) es
  | o, .answer p :: es => Run (o.erase p) es

/-- How often the worker is asked, and how often it answers. -/
def asks : List (Event Peer) → ℕ
  | [] => 0
  | .ask _ :: es => asks es + 1
  | .answer _ :: es => asks es
@[inherit_doc asks] def answers : List (Event Peer) → ℕ
  | [] => 0
  | .ask _ :: es => answers es
  | .answer _ :: es => answers es + 1

/-- However many decisions the worker takes: questions hold it back at most once for each peer, and
once more for each answer it gives. -/
theorem asks_le [Fintype Peer] (es : List (Event Peer)) (o : Finset Peer) (h : Run o es) :
    o.card + asks es ≤ Fintype.card Peer + answers es := by
  induction es generalizing o with
  | nil => exact Finset.card_le_univ o
  | cons e es ih =>
    cases e with
    | ask p =>
      have := ih _ h.2
      rw [Finset.card_insert_of_notMem h.1] at this
      simp only [asks, answers]
      omega
    | answer p =>
      have := ih _ h
      have less := Finset.pred_card_le_card_erase (s := o) (a := p)
      simp only [asks, answers]
      omega

end Asking

end Mettapedia.GSLT.Coordination.HearOrGoOn
