import MettapediaFourColor.NativeOddPairSupply
import MettapediaFourColor.EulerianTwoStarReduction

/-!
# Actual reductions near a marked seam in a five/six sphere

Only the two marked endpoints may have degrees outside five and six.
The degree-two operation removes exactly two incidences at each of its
two surviving neighbours and preserves all other degrees.
-/
namespace FourColor.NativeFiveSixSeamReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def Profile (a b : V) : Prop :=
  ∀ v, v ≠ a → v ≠ b → degree R v = 5 ∨ degree R v = 6

theorem vertex_minimum (geometry : Geometry R) (a b : V) (profile : Profile R a b) :
    6 ≤ Fintype.card V := by
  have lower := NativeTriangularMinimum.minimum_two R geometry
  have terms (v : V) : (6 - (degree R v : ℤ)) ≤
      1 + (if v = a then 3 else 0) + (if v = b then 3 else 0) := by
    have low := lower v
    by_cases first : v = a
    · rw [ite_eq_left first]
      split_ifs <;> omega
    · rw [ite_eq_right first]
      by_cases second : v = b
      · rw [ite_eq_left second]
        omega
      · rw [ite_eq_right second]
        rcases profile v first second with five | six <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  rw [curvature R geometry] at total
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  omega

theorem nonbase (geometry : Geometry R) (a b : V) (profile : Profile R a b) :
    3 < Fintype.card V := by
  have := vertex_minimum R geometry a b profile
  omega

variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (large : 3 < Fintype.card V)

local notation "S" => EulerianTwoStar.reduced R d geometry two large
local notation "q" => EulerianTwoStar.projectVertex R d geometry two large
local notation "a" => R.vertOf (R.alpha d)
local notation "b" => R.vertOf (R.alpha (R.rho d))

theorem two_loss (v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d)) :
    degree S v + (if v.val = a ∨ v.val = b then 2 else 0) = degree R v.val := by
  have away := (EulerianTwoStar.retained_vertex_iff R d geometry two large v.val).mp v.property
  have va := R.no_self_loops d
  have vb : R.vertOf d ≠ b := by
    simpa only [R.vert_rho] using R.no_self_loops (R.rho d)
  have ab := two_rim_distinct_vertices R geometry d two
  have target := EulerianTwoStar.outer_edge_target R d geometry two
  have first_distinct : R.alpha d ≠ R.rho (R.alpha d) := by
    intro same
    have e := congrArg (fun x => R.vertOf (R.alpha x)) same
    rw [R.alpha_involutive,target] at e
    exact vb e
  have second_distinct : R.alpha (R.rho d) ≠ R.alpha (R.rho (R.alpha d)) := by
    intro same
    have e := congrArg R.vertOf (R.alpha.injective same)
    rw [R.vert_rho,R.vert_rho] at e
    exact va e
  have count : ((EulerianTwoStar.removed R d).filter fun x => R.vertOf x = v.val).card =
      if v.val = a ∨ v.val = b then 2 else 0 := by
    by_cases first : v.val = a
    · rw [first]
      simp [EulerianTwoStar.removed,Finset.filter_insert,Finset.filter_singleton,
        R.vert_rho,target,va,ab,ab.symm,first_distinct]
    · by_cases second : v.val = b
      · rw [second]
        simp [EulerianTwoStar.removed,Finset.filter_insert,Finset.filter_singleton,
          R.vert_rho,target,vb,ab,ab.symm,second_distinct]
      · simp [EulerianTwoStar.removed,Finset.filter_insert,Finset.filter_singleton,
          R.vert_rho,target,away.symm,first,Ne.symm first,second,Ne.symm second]
  have balance := EulerianTwoStar.degree_balance R d geometry two large v
  rw [count] at balance
  exact balance

theorem two_edge : (rotationPrimalGraph S).Adj (q a) (q b) := by
  apply (EulerianTwoStar.induced_adjacency R d geometry two large _ _).mpr
  rw [EulerianTwoStar.project_value R d geometry two large a (R.no_self_loops d).symm,
    EulerianTwoStar.project_value R d geometry two large b (by
      simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm)]
  exact ⟨R.rho (R.alpha d),R.vert_rho _,EulerianTwoStar.outer_edge_target R d geometry two⟩

theorem two_profile (profile : Profile R (R.vertOf d) a) : Profile S (q a) (q b) := by
  intro v first second
  have away := (EulerianTwoStar.retained_vertex_iff R d geometry two large v.val).mp v.property
  have av := EulerianTwoStar.project_value R d geometry two large a (R.no_self_loops d).symm
  have bv := EulerianTwoStar.project_value R d geometry two large b (by
    simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm)
  have notA : v.val ≠ a := fun same => first (Subtype.ext (same.trans av.symm))
  have notB : v.val ≠ b := fun same => second (Subtype.ext (same.trans bv.symm))
  have balance := two_loss R d geometry two large v
  rw [ite_eq_right (by tauto : ¬ (v.val = a ∨ v.val = b)),Nat.add_zero] at balance
  rcases profile v.val away notA with five | six
  · exact Or.inl (balance.trans five)
  · exact Or.inr (balance.trans six)

theorem two_other_profile
    (profile : ∀ v, v ≠ R.vertOf d → v ≠ a → v ≠ b →
      degree R v = 5 ∨ degree R v = 6) : Profile S (q a) (q b) := by
  intro v first second
  have away := (EulerianTwoStar.retained_vertex_iff R d geometry two large v.val).mp v.property
  have av := EulerianTwoStar.project_value R d geometry two large a (R.no_self_loops d).symm
  have bv := EulerianTwoStar.project_value R d geometry two large b (by
    simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm)
  have notA : v.val ≠ a := fun same => first (Subtype.ext (same.trans av.symm))
  have notB : v.val ≠ b := fun same => second (Subtype.ext (same.trans bv.symm))
  have balance := two_loss R d geometry two large v
  rw [ite_eq_right (by tauto : ¬ (v.val = a ∨ v.val = b)),Nat.add_zero] at balance
  rcases profile v.val away notA notB with five | six
  · exact Or.inl (balance.trans five)
  · exact Or.inr (balance.trans six)

theorem two_small (profile : Profile R (R.vertOf d) a)
    (small : degree R (R.vertOf d) + degree R a ≤ 6) :
    degree S (q a) + degree S (q b) ≤ 6 := by
  have av := EulerianTwoStar.project_value R d geometry two large a (R.no_self_loops d).symm
  have bv := EulerianTwoStar.project_value R d geometry two large b (by
    simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm)
  have ab := two_rim_distinct_vertices R geometry d two
  have ba : b ≠ R.vertOf d := by
    simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm
  have old := profile b ba ab.symm
  have first := two_loss R d geometry two large (q a)
  have second := two_loss R d geometry two large (q b)
  rw [av,ite_eq_left (Or.inl rfl)] at first
  rw [bv,ite_eq_left (Or.inr rfl)] at second
  omega

include geometry two in
theorem two_neighbours (v : V) (edge : (rotationPrimalGraph R).Adj (R.vertOf d) v) :
    v = a ∨ v = b := by
  obtain ⟨x,source,target⟩ := edge
  have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,source]
  rw [two_star R geometry d two] at member
  rcases Finset.mem_insert.mp member with same | member
  · exact Or.inl (target.symm.trans (congrArg (fun x => R.vertOf (R.alpha x)) same))
  · have same := Finset.mem_singleton.mp member
    exact Or.inr (target.symm.trans (congrArg (fun x => R.vertOf (R.alpha x)) same))

end
end FourColor.NativeFiveSixSeamReduction
