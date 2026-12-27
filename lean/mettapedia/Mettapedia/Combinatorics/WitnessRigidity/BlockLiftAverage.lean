import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftSections

/-!
# An exact weighted bound by averaging over the choices of live positions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {U V J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype J]

omit [Fintype J] in
theorem total (A : Sides J U V) (j : J) :
    (∑ z : U → V, ∏ u, mass (Fintype.card V) (side (A j u) (z u))) ≤
      Fintype.card (U → V) := by
  let f := fun u r => mass (Fintype.card V) (side (A j u) r)
  have e := Fintype.prod_sum f
  have b : (∏ u, ∑ r, f u r) ≤ ∏ _ : U, Fintype.card V :=
    prod_le_prod' fun u _ => unit_bound (A j u)
  rw [e] at b
  simpa [f] using b

theorem average (A : Sides J U V) :
    (∑ z : U → V, price (cubes A z) (Fintype.card V)) ≤
      Fintype.card (U → V) * Fintype.card J := by
  simp_rw [charge]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun j _ => total A j)).trans
  simp [mul_comm]

/-- Every partition of the promised inputs induces a weighted interval
partition at no greater cost. Only nonempty pieces of the section are used. -/
theorem extract [Nonempty V] {F : (U → Bool) → Prop} {A : Sides J U V}
    (h : Sections F A) :
    ∃ z, DisjointCover F (cubes A z) ∧ price (cubes A z) (Fintype.card V) ≤ Fintype.card J := by
  by_contra! e
  have a : ∑ _ : U → V, Fintype.card J < ∑ z : U → V, price (cubes A z) (Fintype.card V) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun z _ => e z (intervals h z))
  have b := average A
  simp only [sum_const,card_univ,smul_eq_mul] at a
  exact b.not_gt a

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
