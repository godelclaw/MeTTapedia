module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# What can an appraisal record change?

Exact recall and influence on a decision are separate properties.
The final two results give a sharp bound on the second and a failure case.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.AppraisalState

variable {H E Q V S : Type}

/-- A state supports both reading and incremental updating. -/
structure Model (step : H → E → H) (read : H → Q → V) (S : Type) where
  encode : H → S
  advance : S → E → S
  answer : S → Q → V
  update_ok : ∀ h e, advance (encode h) e = encode (step h e)
  answer_ok : ∀ h, answer (encode h) = read h

variable {step : H → E → H} {read : H → Q → V}

/-- Exactly when a summary defined by a proposed equivalence relation is
sufficient, without any requirement on labels outside its image. -/
theorem realizable_iff [Nonempty H] (tag : H → S) :
    (∃ m : Model step read S, m.encode = tag) ↔
      ∀ h k, tag h = tag k → read h = read k ∧ ∀ e, tag (step h e) = tag (step k e) := by
  classical
  constructor
  · rintro ⟨m, rfl⟩ h k eq
    exact ⟨by rw [← m.answer_ok h, ← m.answer_ok k, eq],
      fun e => by rw [← m.update_ok h, ← m.update_ok k, eq]⟩
  · intro well
    let pick : S → H := fun s => if p : ∃ h, tag h = s then Classical.choose p
      else Classical.arbitrary H
    have good (h : H) : tag (pick (tag h)) = tag h := by
      have p : ∃ k, tag k = tag h := ⟨h, rfl⟩
      simp only [pick, dite_eq_left p]
      exact Classical.choose_spec p
    exact ⟨⟨tag, fun s e => tag (step (pick s) e), fun s => read (pick s),
      fun h e => (well _ _ (good h)).2 e, fun h => (well _ _ (good h)).1⟩, rfl⟩

/-- Two distinct bits can have the same current display. A later event
that swaps which bit is shown defeats a state made only of that display. -/
theorem current_insufficient :
    ¬ ∃ m : Model (fun h : Bool × Bool => fun _ : Unit => h.swap)
        (fun h _ => h.1 : Bool × Bool → Unit → Bool) Bool, m.encode = Prod.fst := by
  intro existsModel
  have stable := (realizable_iff _).mp existsModel
  have impossible := (stable (false, true) (false, false) rfl).2 ()
  cases impossible

section Display

variable [DecidableEq V]

/-- Use Option V as the value type when a deletion needs to be explicit. -/
def patch (old new : Q → V) (q : Q) : Option V :=
  if new q = old q then none else some (new q)

def applyPatch (old : Q → V) (p : Q → Option V) (q : Q) := (p q).getD (old q)

/-- A receiver may be stale exactly at a position the sender rewrites. -/
theorem replay_iff (old new receiver : Q → V) :
    applyPatch receiver (patch old new) = new ↔ ∀ q, new q = old q → receiver q = old q := by
  constructor
  · intro eq q same
    have := congrFun eq q
    simpa [applyPatch, patch, same] using this
  · intro valid
    funext q
    by_cases same : new q = old q
    · simp [applyPatch, patch, same, valid q same]
    · simp [applyPatch, patch, same]

end Display

/-- Rehearsing a choice with target t retains a fraction r of the old state. -/
def rehearse (r t x : ℚ) : ℕ → ℚ
  | 0 => x
  | n + 1 => r * rehearse r t x n + (1 - r) * t

/-- Compare repeating two different choices from the same initial state. -/
theorem practice_gap (r a b x : ℚ) (n : ℕ) :
    rehearse r a x n - rehearse r b x n = (1 - r ^ n) * (a - b) := by
  induction n with
  | zero => simp [rehearse]
  | succ n ih =>
    rw [rehearse, rehearse, pow_succ]
    linear_combination r * ih

/-- Maximum possible gain on matched cases, before paying for the new
policy. Scores are in [0,1] and cost has the same units. An action can
stand for a complete trajectory, including later uses of memory. -/
theorem can_repay_iff {ι A : Type} [DecidableEq A] (cases : Finset ι)
    (base revised : ι → A) (cost : ℚ) :
    (∃ u : ι → A → ℚ, (∀ i a, 0 ≤ u i a ∧ u i a ≤ 1) ∧
      cost < ∑ i ∈ cases, (u i (revised i) - u i (base i))) ↔
      cost < ((cases.filter fun i => revised i ≠ base i).card : ℚ) := by
  have count : (∑ i ∈ cases, if revised i ≠ base i then (1 : ℚ) else 0) =
      ((cases.filter fun i => revised i ≠ base i).card : ℚ) := by
    rw [← Finset.sum_filter]
    simp
  rw [← count]
  constructor
  · rintro ⟨u, h, better⟩
    refine better.trans_le (Finset.sum_le_sum fun i _ => ?_)
    split
    · exact (sub_le_self _ (h i (base i)).1).trans (h i (revised i)).2
    · rename_i same
      rw [not_ne_iff.mp same, sub_self]
  · intro h
    refine ⟨fun i a => if a ≠ base i then 1 else 0, ?_, ?_⟩
    · intro i a
      by_cases h : a = base i <;> simp [h]
    · simpa using h

/-- Even a perfect record cannot repay a positive cost if the policy
ignores it. This concerns its effect on choices. Logging frequency alone
does not establish the hypothesis. -/
theorem passive_record {ι A R : Type} (cases : Finset ι) (policy : ι → R → A)
    (before after : ι → R) (ignored : ∀ i ∈ cases, ∀ r s, policy i r = policy i s)
    (u : ι → A → ℚ) {cost : ℚ} (paid : 0 < cost) :
    (∑ i ∈ cases, u i (policy i (after i))) - cost <
      ∑ i ∈ cases, u i (policy i (before i)) := by
  rw [Finset.sum_congr rfl fun i hi => congrArg (u i) (ignored i hi (after i) (before i))]
  exact sub_lt_self _ paid

end Mettapedia.CognitiveArchitecture.AppraisalState
