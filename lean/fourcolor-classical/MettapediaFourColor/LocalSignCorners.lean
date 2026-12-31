import MettapediaFourColor.LocalSignFive
import MettapediaFourColor.HexTurnCutRank

/-!
# Integrating corner differences over any field
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
namespace Net
open GoertzelV24StellarDualStructure
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (sph : BridgelessSphericalCubicMapData R)
  {K : Type} [_root_.Field K]

abbrev left (d : R.D) := dartOrbitFace R d

theorem across (d : R.D) : left R (R.rho d) = left R (R.alpha d) := by
  simpa only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive]
    using dartOrbitFace_phi_eq R (R.alpha d)

def positions : (V ⊕ E → K) →ₗ[K] (R.D → K) where
  toFun p d := p (.inr (R.edgeOf d)) - p (.inl (R.vertOf d))
  map_add' _ _ := by funext d; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by funext d; simp [mul_sub]

def sides : (OrbitFace R → K) →ₗ[K] (R.D → K) where
  toFun q d := q (left R d) - q (left R (R.alpha d))
  map_add' _ _ := by funext d; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by funext d; simp [mul_sub]

include sph in
theorem travel {A : Type} (p : R.D → A)
    (turn : ∀ d, p (R.rho d) = p d) (flip : ∀ d, p (R.alpha d) = p d)
    (x y : R.D) : p x = p y := by
  have h := wordReachable_pair_all_of_primalConnected R sph.primalConnected
    sph.vertexRotationCyclic x y
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨g,member,rfl⟩ := step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih.trans (turn _).symm
    · exact ih.trans (flip _).symm

include sph in
theorem kernel_left (p : V ⊕ E → K) (z : positions R p = 0)
    (a b : V ⊕ E) : p a = p b := by
  have atD (d) : p (.inr (R.edgeOf d)) = p (.inl (R.vertOf d)) :=
    sub_eq_zero.mp (congrFun z d)
  let f d := p (.inr (R.edgeOf d))
  have rot (d) : f (R.rho d) = f d := by rw [show f _ = _ from atD (R.rho d),R.vert_rho,← atD]
  have span (d) : f d = f R.outer :=
    travel R sph f rot (by intro u; simp [f,R.edge_alpha]) _ _
  have eq (a : V ⊕ E) : p a = f R.outer := by
    rcases a with v|e
    · have h := sph.spherical.cubic v
      unfold RotationSystem.dartsAt at h
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        (fun d => R.vertOf d = v)).card)
      rw [← (Finset.mem_filter.mp hd).2,← atD]
      exact span d
    have h := R.edge_fiber_two e
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      (fun d => R.edgeOf d = e)).card)
    rw [← (Finset.mem_filter.mp hd).2]
    exact span d
  exact (eq a).trans (eq b).symm

include sph in
theorem kernel_right (q : OrbitFace R → K) (z : sides R q = 0)
    (a b : OrbitFace R) : q a = q b := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R a
  obtain ⟨e,rfl⟩ := exists_dartOrbitFace_eq R b
  have flip u : q (left R (R.alpha u)) = q (left R u) :=
    (sub_eq_zero.mp (congrFun z u)).symm
  exact travel R sph (fun u => q (left R u))
    (fun u => by rw [across,flip]) flip d e

end Net

end
end FourColor.Augment.Local.Sign
