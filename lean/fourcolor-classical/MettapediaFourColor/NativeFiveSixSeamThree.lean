import MettapediaFourColor.NativeFiveSixSeamReduction

/-!
# An adjacent pair of three-stars reduces to a smaller low seam

Delete one marked three-star and then its now two-valent marked neighbour.
Their two common neighbours become the next seam. Each loses exactly three
incidences; all other surviving degrees are unchanged.
-/
namespace FourColor.NativeFiveSixSeamThree

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
open NativeFiveSixSeamReduction

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)
  (other : degree R (neighbour R d 0) = 3)
  (profile : Profile R (R.vertOf d) (neighbour R d 0))

local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "q" => NativeThreeStar.project R d geometry three
local notation "B" => q (neighbour R d 0)
local notation "C" => q (neighbour R d 1)
local notation "D" => q (neighbour R d 2)

include other profile in
theorem supplied :
    ∃ e : (S).D, ∃ two : degree S ((S).vertOf e) = 2, ∃ large : 3 <
      Fintype.card (EulerianDartDeletion.Vertex R (NativeThreeStar.keep R d)),
      let T := EulerianTwoStar.reduced S e (sphere_reduced R d geometry three) two large
      let p := EulerianTwoStar.projectVertex S e (sphere_reduced R d geometry three) two large
      Profile T (p ((S).vertOf ((S).alpha e))) (p ((S).vertOf ((S).alpha ((S).rho e)))) ∧
        degree T (p ((S).vertOf ((S).alpha e))) +
          degree T (p ((S).vertOf ((S).alpha ((S).rho e)))) ≤ 6 := by
  have sphere := sphere_reduced R d geometry three
  have value (i : Fin 3) : (q (neighbour R d i)).val = neighbour R d i :=
    project_value R d geometry three _ (neighbour_away R d i)
  have injective := neighbour_injective R d geometry three
  have distinct (i j : Fin 3) (different : i ≠ j) :
      q (neighbour R d i) ≠ q (neighbour R d j) := by
    intro same
    apply different
    apply injective
    exact (value i).symm.trans ((congrArg Subtype.val same).trans (value j))
  have edge (i j : Fin 3) (different : i ≠ j) :
      (rotationPrimalGraph S).Adj (q (neighbour R d i)) (q (neighbour R d j)) := by
    apply (induced_adjacency R d geometry three _ _).mpr
    rw [value i,value j]
    exact neighbour_adj R d geometry three i j different
  have bTwo : degree S B = 2 := by
    have balance := neighbour_degree R d geometry three 0
    omega
  have count := NativeThreeStar.vertex_count R d geometry three
  have lower := NativeFiveSixSeamReduction.vertex_minimum R geometry
    (R.vertOf d) (neighbour R d 0) profile
  have large : 3 < Fintype.card (EulerianDartDeletion.Vertex R (NativeThreeStar.keep R d)) := by
    omega
  obtain ⟨e,source,target⟩ := edge 0 1 (by decide)
  have two : degree S ((S).vertOf e) = 2 := by rw [source]; exact bTwo
  have otherRim : (S).vertOf ((S).alpha ((S).rho e)) = D := by
    have near := edge 0 2 (by decide)
    rw [← source] at near
    rcases two_neighbours S e sphere two D near with first | second
    · exact False.elim (distinct 2 1 (by decide) (first.trans target))
    · exact second.symm
  refine ⟨e,two,large,?_,?_⟩
  · apply two_other_profile S e sphere two large
    intro v away first second
    have oldAway := (retained_vertex_iff R d geometry three v.val).mp v.property
    have notB : v.val ≠ neighbour R d 0 := by
      intro same
      exact away ((Subtype.ext (same.trans (value 0).symm)).trans source.symm)
    have notC : v.val ≠ neighbour R d 1 := by
      intro same
      exact first ((Subtype.ext (same.trans (value 1).symm)).trans target.symm)
    have notD : v.val ≠ neighbour R d 2 := by
      intro same
      exact second ((Subtype.ext (same.trans (value 2).symm)).trans otherRim.symm)
    have remote : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
      rintro ⟨x,src,dst⟩
      obtain ⟨i,rfl⟩ := hub_dart R d geometry three x src
      have same : v.val = neighbour R d i := dst.symm
      fin_cases i
      · exact notB same
      · exact notC same
      · exact notD same
    have balance := degree_loss R d geometry three v
    rw [ite_eq_right remote,Nat.add_zero] at balance
    rcases profile v.val oldAway notB with five | six
    · exact Or.inl (balance.trans five)
    · exact Or.inr (balance.trans six)
  · let p := EulerianTwoStar.projectVertex S e sphere two large
    have cAway : (S).vertOf ((S).alpha e) ≠ (S).vertOf e := ((S).no_self_loops e).symm
    have dAway : (S).vertOf ((S).alpha ((S).rho e)) ≠ (S).vertOf e := by
      simpa only [(S).vert_rho] using ((S).no_self_loops ((S).rho e)).symm
    have cv := EulerianTwoStar.project_value S e sphere two large _ cAway
    have dv := EulerianTwoStar.project_value S e sphere two large _ dAway
    have first := two_loss S e sphere two large (p ((S).vertOf ((S).alpha e)))
    have second := two_loss S e sphere two large (p ((S).vertOf ((S).alpha ((S).rho e))))
    rw [cv,ite_eq_left (Or.inl rfl),target] at first
    rw [dv,ite_eq_left (Or.inr rfl),otherRim] at second
    have cBalance := neighbour_degree R d geometry three 1
    have dBalance := neighbour_degree R d geometry three 2
    have cOld := profile (neighbour R d 1) (neighbour_away R d 1)
      (injective.ne (by decide : (1 : Fin 3) ≠ 0))
    have dOld := profile (neighbour R d 2) (neighbour_away R d 2)
      (injective.ne (by decide : (2 : Fin 3) ≠ 0))
    have bound : degree (EulerianTwoStar.reduced S e sphere two large) (p C) +
        degree (EulerianTwoStar.reduced S e sphere two large) (p D) ≤ 6 := by omega
    simpa only [target,otherRim] using bound

end
end FourColor.NativeFiveSixSeamThree
