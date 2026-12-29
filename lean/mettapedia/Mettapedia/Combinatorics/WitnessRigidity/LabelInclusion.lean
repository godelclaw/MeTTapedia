import Mettapedia.Combinatorics.WitnessRigidity.LabelAvoidPair

/-!
# Inclusion and exclusion for the exact value without enumerating permutations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

theorem classes_disjoint (f : Y → L) {a b : L} (h : a ≠ b) :
    Disjoint (classOf f a) (classOf f b) := by
  exact disjoint_left.mpr fun _ ha hb => h ((mem_classOf.mp ha).symm.trans (mem_classOf.mp hb))

theorem classUnion (f : Y → L) (U : Finset L) :
    (U.biUnion (classOf f)).card = ∑ a ∈ U, sizeOfClass f a :=
  card_biUnion (fun _ _ _ _ h => classes_disjoint _ h)

omit [Fintype Y] in
theorem tick_prod {α : Type*} (p : α → Prop) (s : Finset α) :
    (∏ i ∈ s, (tick (p i) : ℤ)) = (tick (∀ i ∈ s, p i) : ℤ) := by
  by_cases h : ∀ i ∈ s, p i
  · rw [tick_true h]
    exact (prod_eq_one (fun i hi => by rw [tick_true (h i hi),Nat.cast_one])).trans
      Nat.cast_one.symm
  obtain ⟨i,hi,hn⟩ := not_forall.mp h |>.imp fun i hi => not_imp.mp hi
  rw [tick_false h,Nat.cast_zero]
  exact prod_eq_zero hi (by simp [hn])

variable [Fintype L]

theorem inclusion (f : Y → L) (S : Finset Y) (σ : Perm Y) :
    (tick (Onto (f ∘ σ) S) : ℤ) = ∑ U ∈ (univ : Finset L).powerset,
      (-1 : ℤ)^U.card * tick (avoids (U.biUnion (classOf f)) S σ) := by
  let p := fun a => avoids (classOf f a) S σ
  have he : Onto (f ∘ σ) S ↔ ∀ a ∈ (univ : Finset L), ¬ p a := by
    simp [p,avoids,Onto]
  have hi (a : L) : (tick (¬ p a) : ℤ) = 1 - tick (p a) := by
    by_cases h : p a <;> simp [h]
  rw [he,← tick_prod]
  simp_rw [hi]
  rw [prod_sub]
  refine sum_congr rfl fun U _ => ?_
  have hh : (∀ a ∈ U, p a) ↔ avoids (U.biUnion (classOf f)) S σ := by
    constructor
    · intro h y hy hb
      obtain ⟨a,ha,hh⟩ := mem_biUnion.mp hb
      exact h a ha y hy hh
    · intro h a ha y hy hb
      exact h y hy (mem_biUnion.mpr ⟨a,ha,hb⟩)
  rw [tick_prod,hh]
  simp

def ontoNumber (m r : ℕ) (sizes : L → ℕ) : ℤ :=
  ∑ U ∈ (univ : Finset L).powerset, (-1 : ℤ)^U.card * (m - ∑ a ∈ U, sizes a).choose r

theorem onto_eq (f : Y → L) (S : Finset Y) :
    (counts f S : ℤ) * (Fintype.card Y).choose S.card =
      Fintype.card (Perm Y) * ontoNumber (Fintype.card Y) S.card (sizeOfClass f) := by
  unfold counts ontoNumber
  rw [Nat.cast_sum]
  simp_rw [inclusion]
  rw [sum_comm,sum_mul,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  have hh := congrArg (Nat.cast : ℕ → ℤ) (avoid_choose (U.biUnion (classOf f)) S)
  rw [classUnion,Nat.cast_mul,Nat.cast_mul] at hh
  rw [← mul_sum,← Nat.cast_sum,mul_assoc,show
    (∑ σ, tick (avoids (U.biUnion (classOf f)) S σ)) = avoiding (U.biUnion (classOf f)) S
    from rfl,hh,mul_left_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
