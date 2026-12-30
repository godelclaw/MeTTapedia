import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionRowsFour

/-!
# Lifting joint observations and certifying new pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} {T S : Finset I} {x y z : I} {i j : Four}
variable [Fintype I] {V : Four → Finset (Finset I)} {R : Table I}


def shared (A : Finset (Finset I)) (x y z : I) := A.filter fun T => x ∈ T ∧ (y ∈ T ∨ z ∈ T)

omit [Fintype I] in
theorem in_shared {A : Finset (Finset I)} :
    T ∈ shared A x y z ↔ T ∈ A ∧ x ∈ T ∧ (y ∈ T ∨ z ∈ T) := mem_filter

omit [Fintype I] in
theorem single (A : Finset (Finset I)) (x y : I) : joint A x y = joined A x y y := by
  simp [joint,joined]

theorem internal (R : Table I) (V : Four → Finset (Finset I)) (i : Four)
    (hy : x ≠ y) (hz : x ≠ z) :
    joined (assemble R V) (i,x) (i,y) (i,z) = joined (V i) x y z := by
  have he : shared (assemble R V) (i,x) (i,y) (i,z) =
      (shared (V i) x y z).image (liftRow i) := by
    ext U
    rw [in_shared]
    constructor
    · rintro ⟨hu,hx,ht⟩
      obtain ⟨T,hm,rfl⟩ := ht.elim (fun h => inside hu hx h hy) (fun h => inside hu hx h hz)
      exact mem_image.mpr ⟨_,in_shared.mpr ⟨hm,(in_lift.mp hx).2,
        ht.imp (fun h => (in_lift.mp h).2) (fun h => (in_lift.mp h).2)⟩,rfl⟩
    intro ht
    obtain ⟨T,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hx,ht⟩ := in_shared.mp hm
    exact ⟨in_assembly.mpr (.inl ⟨_,_,hm,rfl⟩),in_lift.mpr ⟨rfl,hx⟩,
      ht.imp (fun h => in_lift.mpr ⟨rfl,h⟩) (fun h => in_lift.mpr ⟨rfl,h⟩)⟩
  exact (congrArg Finset.card he).trans (card_image_of_injective _ (lift_inj _))

theorem same_group (R : Table I) (V : Four → Finset (Finset I)) (i : Four) (hy : x ≠ y) :
    joint (assemble R V) (i,x) (i,y) = joint (V i) x y := by
  rw [single,single (V i),internal R V i hy hy]

theorem different_groups (R : Table I) (V : Four → Finset (Finset I)) (h : i ≠ j) (x y : I) :
    joint (assemble R V) (i,x) (j,y) = 1 := by
  obtain ⟨p,⟨hx,hy⟩,hp⟩ := R.complete h x y
  rw [single]
  change (shared _ _ _ _).card = 1
  apply card_eq_one.mpr
  refine ⟨transversal R p,?_⟩
  ext U
  rw [in_shared,or_self,mem_singleton]
  constructor
  · rintro ⟨hu,ha,hb⟩
    rcases in_assembly.mp hu with ⟨k,T,_,rfl⟩|⟨q,rfl⟩
    · exact False.elim (h ((in_lift.mp ha).1.symm.trans (in_lift.mp hb).1))
    rw [hp q ⟨in_transversal.mp ha,in_transversal.mp hb⟩]
  rintro rfl
  exact ⟨in_assembly.mpr (.inr ⟨p,rfl⟩),in_transversal.mpr hx,in_transversal.mpr hy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
