import MettapediaFourColor.LocalCrossSlice

/-!
# A positive support with no dispensable detours

A nonempty set of oriented darts is a single directed circuit if every
dart can return along the others and deletion of any other dart makes
that impossible. In particular there cannot be two exits or two entries
at the same vertex.
-/
namespace FourColor.Augment.Local.Sign.Net.Crossing
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24StellarDualStructure
attribute [local instance] Classical.propDecidable
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (sph : BridgelessSphericalCubicMapData R)
  (m : R.D) (b : R.D → Prop)

variable {a c : OrbitFace R} {t : OrbitFace R → ℚ} {T : Set R.D}

def Returns (T : Set R.D) (d : R.D) := Around R d (fun i => i ∉ T)

structure Circuit (T : Set R.D) : Prop where
  live : T.Nonempty
  lap : ∀ d ∈ T, Returns R T d
  need : ∀ d ∈ T, ∀ e ∈ T, d ≠ e → ¬ Returns R (T \ {e}) d

include sph in
theorem live (h : t c < t a) : (downs R t).Nonempty := by
  by_contra no
  have up (d : R.D) : t (left R d) ≤ t (left R (R.alpha d)) :=
    le_of_not_gt (fun z => no ⟨d,z⟩)
  have flat : sides R t = 0 := by
    funext d
    exact sub_eq_zero.mpr ((up d).antisymm (by
      simpa only [R.alpha_involutive] using up (R.alpha d)))
  exact h.ne (kernel_right R sph _ flat c a)

theorem lap (h : m ∈ downs R t) : Returns R (downs R t) m := by
  refine (one R m (fun i => i ∉ downs R t)).resolve_right ?_
  intro z
  have le {i j} (u : Relation.ReflTransGen (Seek R m (fun i => i ∉ downs R t)) i j) :
      t i ≤ t j := by
    induction u with
    | refl => exact le_rfl
    | tail _ step ih =>
      obtain ⟨d,_,k,rfl,rfl⟩ := step
      exact ih.trans (le_of_not_gt k)
  exact (not_le_of_gt (show t (left R (R.alpha m)) < t (left R m) from h)) (le z)

include sph in
theorem circuit (h : Least R a c t) : Circuit R (downs R t) := by
  refine ⟨live R sph h.1,fun d => lap R d,?_⟩
  intro d hd e he ne walked
  let S := downs R t \ {e}
  have first : d ∈ S := ⟨hd,ne⟩
  obtain ⟨r,eq,bound⟩ := height R sph d (fun i => i ∉ S) walked
  have drop : d ∈ downs R r := by
    change r (left R (R.alpha d)) < r (left R d)
    linarith
  have sub : downs R r ⊆ S := by
    intro k hit
    by_cases kd : k = d
    · exact kd.symm ▸ first
    by_cases flip : k = R.alpha d
    · subst k
      simp only [downs,Set.mem_ofPred,R.alpha_involutive] at hit
      linarith
    by_contra fail
    exact (bound k ⟨kd,flip⟩ fail).not_gt hit
  have all := indivisible R d h drop (sub.trans Set.sdiff_subset)
  exact (sub (all he)).2 rfl

end
end FourColor.Augment.Local.Sign.Net.Crossing
