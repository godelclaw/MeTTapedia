import MettapediaFourColor.NativeOddPairSupply

/-!
# A three-star moves the adjacent odd pair to its other rim edge

The odd hub and its first odd neighbour disappear from the odd set.
The other two neighbours become odd and remain adjacent. Every statement
uses the actual retained dart degrees and whole induced native graph.
-/
namespace FourColor.NativeOddPairThreeMove

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeOddPairSupply NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)
  (only : Only R (R.vertOf d) (neighbour R d 0))

local notation "S" => reduced R d geometry three
local notation "q" => project R d geometry three

include only in
theorem only_reduced : Only S (q (neighbour R d 1)) (q (neighbour R d 2)) := by
  intro v
  have away := (retained_vertex_iff R d geometry three v.val).mp v.property
  have eq_project (i : Fin 3) : v = q (neighbour R d i) ↔ v.val = neighbour R d i := by
    have value := project_value R d geometry three _ (neighbour_away R d i)
    exact ⟨fun same => (congrArg Subtype.val same).trans value,
      fun same => Subtype.ext (same.trans value.symm)⟩
  rw [eq_project 1,eq_project 2]
  have distinct01 : neighbour R d 0 ≠ neighbour R d 1 :=
    (neighbour_injective R d geometry three).ne (by decide)
  have distinct02 : neighbour R d 0 ≠ neighbour R d 2 :=
    (neighbour_injective R d geometry three).ne (by decide)
  have distinct12 : neighbour R d 1 ≠ neighbour R d 2 :=
    (neighbour_injective R d geometry three).ne (by decide)
  have near : (rotationPrimalGraph R).Adj (R.vertOf d) v.val ↔
      v.val = neighbour R d 0 ∨ v.val = neighbour R d 1 ∨ v.val = neighbour R d 2 := by
    constructor
    · rintro ⟨x,source,target⟩
      obtain ⟨i,rfl⟩ := hub_dart R d geometry three x source
      have same : v.val = neighbour R d i := target.symm
      fin_cases i
      · exact Or.inl same
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr same)
    · rintro (same | same | same) <;> rw [same]
      all_goals exact ⟨spoke R d _,spoke_source R d _,rfl⟩
  have balance := degree_loss R d geometry three v
  rw [near] at balance
  have old := only v.val
  simp only [away,false_or] at old
  by_cases first : v.val = neighbour R d 0 <;>
    by_cases second : v.val = neighbour R d 1 <;>
    by_cases third : v.val = neighbour R d 2 <;>
    simp_all [Nat.odd_iff] <;> omega

theorem edge_reduced :
    (rotationPrimalGraph S).Adj (q (neighbour R d 1)) (q (neighbour R d 2)) := by
  apply (induced_adjacency R d geometry three _ _).mpr
  rw [project_value R d geometry three _ (neighbour_away R d 1),
    project_value R d geometry three _ (neighbour_away R d 2)]
  exact neighbour_adj R d geometry three 1 2 (by decide)

end
end FourColor.NativeOddPairThreeMove
