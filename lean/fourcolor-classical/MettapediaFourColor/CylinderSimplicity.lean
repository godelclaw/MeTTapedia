import MettapediaFourColor.CylinderDegrees

/-!
# Simplicity of the native cylinder

The ordered ends of each dart determine its face position. Width at
least three excludes reversed duplicates on a ring; row order excludes
parallel edges between different bands.
-/

namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

include noFixed in
set_option maxHeartbeats 1600000 in
theorem source_pair_injective (noTwo : ∀ i, c (c i) ≠ i) :
    Function.Injective (fun d : Dart k I => (source k c d,source k c (flip k c d))) := by
  intro a b equal
  have h1 := congrArg Prod.fst equal
  have h2 := congrArg Prod.snd equal
  simp only [reverse_source_target] at h2
  clear equal
  rcases a with ⟨⟨ak,p⟩,i⟩
  rcases b with ⟨⟨bk,q⟩,j⟩
  rcases ak with ac | ⟨aside,ar⟩ <;> rcases bk with bc | ⟨bside,br⟩
  all_goals try cases ac
  all_goals try cases bc
  all_goals try cases aside
  all_goals try cases bside
  all_goals try have abound := ar.isLt
  all_goals try have bbound := br.isLt
  all_goals fin_cases p <;> fin_cases q
  all_goals simp [-Fin.val_eq_zero_iff,source,face,lower,upper] at h1 h2
  all_goals simp only [Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
    Bool.false_eq_true, Bool.true_eq_false,reduceCtorEq,true_and,false_and,Fin.ext_iff] at h1 h2 ⊢
  all_goals try omega
  all_goals grind

theorem simple (noTwo : ∀ i, c (c i) ≠ i) :
    Function.Injective (system k c root noFixed).endpoints :=
  SimpleSphericalBacking.endpoint_injective _ (source_pair_injective k c noFixed noTwo)

theorem simple_sphere (rim : ∀ i j, c.SameCycle i j) (noTwo : ∀ i, c (c i) ≠ i) :
    SphericalSixStarSupply.Sphere (rotationPrimalGraph (system k c root noFixed))
      (graphData (system k c root noFixed) (simple k c root noFixed noTwo)) :=
  SimpleSphericalBacking.sphere _ (geometry k c root noFixed rim) (simple k c root noFixed noTwo)

end
end FourColor.CylinderDarts
