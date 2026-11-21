import MettapediaFourColor.NativeFiveSixSeamThree

/-!
# A five/six sphere cannot have a low adjacent seam

Outside the two marked adjacent vertices every degree is five or six.
If their degree sum were at most six, actual two- and three-star deletions
would give a strictly smaller sphere with the same property. Curvature
excludes the small terminal. No colouring theorem is used.
-/
namespace FourColor.NativeFiveSixSeamSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeFiveSixSeamReduction

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem exclude (R : RotationSystem V E) (geometry : Geometry R)
    (a b : V) (profile : Profile R a b) (edge : (rotationPrimalGraph R).Adj a b)
    (small : degree R a + degree R b ≤ 6) : False := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    have lower := NativeTriangularMinimum.minimum_two R geometry
    by_cases two : degree R a = 2 ∨ degree R b = 2
    · obtain ⟨u,v,adjacent,profile',two',small'⟩ : ∃ u v : V,
          (rotationPrimalGraph R).Adj u v ∧ Profile R u v ∧ degree R u = 2 ∧
            degree R u + degree R v ≤ 6 := by
        rcases two with first | second
        · exact ⟨a,b,edge,profile,first,small⟩
        · exact ⟨b,a,edge.symm,fun v x y => profile v y x,second,by omega⟩
      obtain ⟨d,source,target⟩ := adjacent
      have atTwo : degree R (R.vertOf d) = 2 := by rw [source]; exact two'
      have marked : Profile R (R.vertOf d) (R.vertOf (R.alpha d)) := by
        rw [source,target]
        exact profile'
      have large := nonbase R geometry _ _ marked
      let S := EulerianTwoStar.reduced R d geometry atTwo large
      let q := EulerianTwoStar.projectVertex R d geometry atTwo large
      have strict : Fintype.card S.D < n := by
        rw [← size]
        exact EulerianTwoStar.strict_darts R d geometry atTwo large
      have oldSmall : degree R (R.vertOf d) + degree R (R.vertOf (R.alpha d)) ≤ 6 := by
        simpa only [source,target] using small'
      exact ih (Fintype.card S.D) strict S
        (EulerianTwoStar.sphere_reduced R d geometry atTwo large)
        (q (R.vertOf (R.alpha d))) (q (R.vertOf (R.alpha (R.rho d))))
        (two_profile R d geometry atTwo large marked) (two_edge R d geometry atTwo large)
        (two_small R d geometry atTwo large marked oldSmall) rfl
    · have atA : degree R a = 3 := by have := lower a; have := lower b; omega
      have atB : degree R b = 3 := by have := lower a; have := lower b; omega
      obtain ⟨d,source,target⟩ := edge
      have three : degree R (R.vertOf d) = 3 := by rw [source]; exact atA
      have zero : NativeThreeStar.neighbour R d 0 = b := by
        simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,NativeThreeStar.spoke,
          Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using target
      have other : degree R (NativeThreeStar.neighbour R d 0) = 3 := by rw [zero]; exact atB
      have marked : Profile R (R.vertOf d) (NativeThreeStar.neighbour R d 0) := by
        rw [source,zero]
        exact profile
      let S := NativeThreeStar.reduced R d geometry three
      have sphere := NativeThreeStar.sphere_reduced R d geometry three
      obtain ⟨e,two,large,profile',small'⟩ :=
        NativeFiveSixSeamThree.supplied R d geometry three other marked
      let T := EulerianTwoStar.reduced S e sphere two large
      let p := EulerianTwoStar.projectVertex S e sphere two large
      have strict : Fintype.card T.D < n := by
        have first := NativeThreeStar.strict_darts R d geometry three
        have second := EulerianTwoStar.strict_darts S e sphere two large
        change Fintype.card S.D < Fintype.card R.D at first
        change Fintype.card T.D < Fintype.card S.D at second
        omega
      exact ih (Fintype.card T.D) strict T
        (EulerianTwoStar.sphere_reduced S e sphere two large)
        (p (S.vertOf (S.alpha e))) (p (S.vertOf (S.alpha (S.rho e))))
        profile' (two_edge S e sphere two large) small' rfl

theorem degree_sum (R : RotationSystem V E) (geometry : Geometry R)
    (a b : V) (profile : Profile R a b) (edge : (rotationPrimalGraph R).Adj a b) :
    7 ≤ degree R a + degree R b := by
  by_contra small
  exact exclude R geometry a b profile edge (by omega)

end
end FourColor.NativeFiveSixSeamSupply
