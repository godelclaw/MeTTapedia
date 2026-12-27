import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftExact

/-!
# A signed rectangle bound with prices on projected columns

A column can occur only if every projected row accepts it. The rows
within one fibre can be chosen together for that column price.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

variable {X Y I J : Type*} [Fintype J]

def charge (r : I → J → Prop) (price : J → ℤ) (P : Finset I) : ℤ :=
  (P.card : ℤ) * ∑ j, if ∀ i ∈ P, r i j then price j else 0

theorem projection [DecidableEq I] [DecidableEq J] (w : X → Y → ℤ) (A : Finset X) (B : Finset Y)
    (f : X → I) (g : Y → J) (r : I → J → Prop) (price : J → ℤ)
    (pos : ∀ j, 0 ≤ price j)
    (ok : ∀ x ∈ A, ∀ y ∈ B, r (f x) (g y))
    (localBound : ∀ i j, r i j →
      mass w (A.filter fun x => f x = i) (B.filter fun y => g y = j) ≤ price j) :
    mass w A B ≤ charge r price (A.image f) := by
  let P := A.image f
  let C := fun i => A.filter fun x => f x = i
  let D := fun j => B.filter fun y => g y = j
  have E : mass w A B = ∑ i ∈ P, ∑ j, mass w (C i) (D j) := by
    have e (i) : (∑ j, mass w (C i) (D j)) = mass w (C i) B :=
      sum_fiberwise B g (fun y => ∑ x ∈ C i, w x y)
    simp_rw [e]
    unfold mass
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun y _ => ?_
    exact (sum_fiberwise_of_maps_to (g := f) (s := A) (t := P)
      (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩) (fun x => w x y)).symm
  rw [E,charge,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => sum_le_sum fun j _ => ?_
  rcases (D j).eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h]
    simp only [mass,sum_empty]
    split
    · exact pos j
    · exact le_rfl
  · have all : ∀ a ∈ P, r a j := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      rw [← e]
      exact ok x hx y hy
    rw [ite_eq_left all]
    exact localBound i j (all i hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
