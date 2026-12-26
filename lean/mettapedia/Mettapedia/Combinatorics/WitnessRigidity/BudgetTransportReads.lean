import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransport
import Mettapedia.Combinatorics.WitnessRigidity.DisclosureReads

/-!
# The cost of recovering a single feasibility observation

The input is an unknown subset of a finite universe. The only accessible
bits say whether this subset intersects selected old tests. A strategy may
branch on replies and compute freely between observations.

Run a correct decision strategy on the entire complement of the target.
Its one transcript must cover the target by tests lying inside it. The
very same list of queries works nonadaptively on every input. Hence even
an arbitrary constraint on the list of reads is preserved.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset Disclosure
open scoped Classical
variable {W I X P : Type*} {A : I → Finset W} {a s t : Finset W}

def Hit (s a : Finset W) := ∃ w ∈ s, w ∈ a

noncomputable def answer (A : I → Finset W) (s : Finset W) (i : I) :=
  decide (Hit s (A i))

theorem answer_iff {i : I} : answer A s i = true ↔ Hit s (A i) := by
  simp [answer]

def Decides (A : I → Finset W) (t a : Finset W) (p : Strategy I Bool) :=
  ∀ s ⊆ t, (p.run (answer A s)).2 = true ↔ Hit s a

def Schedule (A : I → Finset W) (a : Finset W) (l : List I) :=
  ∀ w ∈ a, ∃ i ∈ l, w ∈ A i ∧ A i ⊆ a

/-- All tests are taken relative to the same finite universe. -/
theorem Decides.schedule (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) {p : Strategy I Bool}
    (h : Decides A t a p) : Schedule A a (p.run (answer A (t \ a))).1 := by
  intro w hw
  let d := t \ a
  have hd : d ⊆ t := sdiff_subset
  have no : ¬ Hit d a := fun ⟨_, e, f⟩ => (mem_sdiff.mp e).2 f
  have yes : Hit (insert w d) a := ⟨w, mem_insert_self _ _, hw⟩
  by_contra! miss
  have same : p.run (answer A d) = p.run (answer A (insert w d)) := by
    refine p.agree _ _ fun i hi => Bool.eq_iff_iff.mpr ?_
    rw [answer_iff, answer_iff]
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨v, mem_insert_of_mem hv, e⟩
    · rintro ⟨v, hv, e⟩
      rcases mem_insert.mp hv with rfl | hv
      · obtain ⟨u, hu, bad⟩ := Finset.not_subset.mp (miss i hi e)
        exact ⟨u, mem_sdiff.mpr ⟨sub i hu, bad⟩, hu⟩
      · exact ⟨v, hv, e⟩
  apply no
  rw [← h d hd, same]
  exact (h _ (insert_subset (ha hw) hd)).mpr yes

/-- Read the whole list in order, ignoring replies to tests extending outside
the target. A positive reply to a contained test suffices. -/
noncomputable def batch (A : I → Finset W) (a : Finset W) : List I → Strategy I Bool
  | [] => .stop false
  | i :: l => .ask i fun b =>
      (batch A a l).bind fun c => .stop (c || (b && decide (A i ⊆ a)))

theorem batch_trace (A : I → Finset W) (a : Finset W) (l : List I) (f : I → Bool) :
    ((batch A a l).run f).1 = l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [batch, Strategy.run, Strategy.run_bind, ih]

theorem batch_iff (A : I → Finset W) (a : Finset W) (l : List I) (s : Finset W) :
    ((batch A a l).run (answer A s)).2 = true ↔
      ∃ i ∈ l, Hit s (A i) ∧ A i ⊆ a := by
  induction l with
  | nil => simp [batch, Strategy.run]
  | cons i l ih =>
    simp [batch, Strategy.run, Strategy.run_bind, ih, answer_iff, or_comm]

theorem Schedule.decides {l : List I} (h : Schedule A a l) (t : Finset W) :
    Decides A t a (batch A a l) := by
  intro s _
  rw [batch_iff]
  constructor
  · rintro ⟨_, _, ⟨w, hw, e⟩, sub⟩
    exact ⟨w, hw, sub e⟩
  · rintro ⟨w, hw, e⟩
    obtain ⟨i, hi, he, sub⟩ := h w e
    exact ⟨i, hi, ⟨w, hw, he⟩, sub⟩

/-- The permission predicate can inspect multiplicity and order as well as
additive cost. It depends only on the list of queries, not their replies. -/
theorem decision_iff (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) (permit : List I → Prop) :
    (∃ p, Decides A t a p ∧ ∀ s ⊆ t, permit (p.run (answer A s)).1) ↔
      ∃ l, Schedule A a l ∧ permit l := by
  constructor
  · rintro ⟨p, h, bound⟩
    exact ⟨_, h.schedule sub ha, bound _ sdiff_subset⟩
  · rintro ⟨l, h, ok⟩
    exact ⟨_, h.decides t, fun _ _ => by rwa [batch_trace]⟩

theorem schedule_iff :
    (∃ l, Schedule A a l) ↔ ∀ w ∈ a, ∃ i, w ∈ A i ∧ A i ⊆ a := by
  constructor
  · rintro ⟨_, h⟩ w hw
    obtain ⟨i, _, e⟩ := h w hw
    exact ⟨i, e⟩
  · intro h
    choose f hf using fun w : ↥a => h w w.property
    refine ⟨(univ.image f).toList, fun w hw => ?_⟩
    exact ⟨f ⟨w, hw⟩, mem_toList.mpr (mem_image_of_mem f (mem_univ _)), hf ⟨w, hw⟩⟩

theorem recovery_iff (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) :
    (∃ p, Decides A t a p) ↔ ∀ w ∈ a, ∃ i, w ∈ A i ∧ A i ⊆ a := by
  simpa only [implies_true, and_true] using
    (decision_iff sub ha (fun _ => True)).trans (by simpa using (schedule_iff (A := A) (a := a)))

variable [Preorder P] {R : W → X → Prop} {p : W → X → P}

theorem tests_subset (R : W → X → Prop) (p : W → X → P) (t : Finset W) (z : X × P) :
    tests R p t z ⊆ t := by
  rintro w hw
  obtain ⟨x,b⟩ := z
  exact (mem_tests.mp hw).1

theorem safe_iff_decisions {Y Q : Type*} [Preorder Q] {S : W → Y → Prop} {q : W → Y → Q} :
    Safe R p S q t ↔
      ∀ z, ∃ alg, Decides (tests R p t) t (tests S q t z) alg := by
  rw [safe_iff_unions]
  exact forall_congr' fun z =>
    union_iff.trans (recovery_iff (tests_subset R p t) (tests_subset S q t z)).symm

end Mettapedia.Combinatorics.WitnessRigidity.Priced
