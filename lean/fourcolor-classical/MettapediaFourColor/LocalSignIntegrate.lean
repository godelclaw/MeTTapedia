import MettapediaFourColor.LocalSignCorners

/-!
# One equation on each face suffices for the corner data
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

theorem difference (p : V ⊕ E → K) (q : OrbitFace R → K) :
    positions R p ⬝ᵥ sides R q = 0 := by
  let a := fun e => p (Sum.inr e)
  let b := fun v => p (Sum.inl v)
  let z := q ∘ left R
  have edges : (∑ d, a (R.edgeOf d) * z (R.alpha d)) =
      ∑ d, a (R.edgeOf d) * z d := by
    simpa only [R.edge_alpha] using Equiv.sum_comp R.alpha (fun d => a (R.edgeOf d) * z d)
  have corners : (∑ d, b (R.vertOf d) * z (R.alpha d)) =
      ∑ d, b (R.vertOf d) * z d := by
    simpa only [z,Function.comp_apply,R.vert_rho,across] using
      Equiv.sum_comp R.rho (fun d => b (R.vertOf d) * z d)
  change (∑ d, (a (R.edgeOf d) - b (R.vertOf d)) * (z d - z (R.alpha d))) = 0
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,edges,corners,sub_self]

theorem flux (x : R.D → K) (q : OrbitFace R → K) :
    x ⬝ᵥ sides R q = ∑ d, (x (R.rho d) - x d) * q (left R (R.rho d)) := by
  have shift : (∑ d, x (R.rho d) * q (left R (R.rho d))) =
      ∑ d, x d * q (left R d) :=
    Equiv.sum_comp R.rho (fun d => x d * q (left R d))
  change (∑ d, x d * (q (left R d) - q (left R (R.alpha d)))) = _
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,shift,across]

def FaceLaw (v : V → K) :=
  ∀ a : OrbitFace R, ∑ d ∈ univ.filter (fun d => left R d = a), v (R.vertOf d) = 0

def Reads (x : R.D → K) (v : V → K) :=
  ∀ d, x (R.rho d) - x d = v (R.vertOf d)

theorem collect (x : R.D → K) (v : V → K) (h : Reads R x v) (q : OrbitFace R → K) :
    x ⬝ᵥ sides R q = ∑ a : OrbitFace R,
      (∑ d ∈ univ.filter (fun d => left R d = a), v (R.vertOf d)) * q a := by
  rw [flux]
  unfold Reads at h
  simp_rw [h]
  have shift : (∑ d, v (R.vertOf d) * q (left R (R.rho d))) =
      ∑ d, v (R.vertOf d) * q (left R d) := by
    simpa only [R.vert_rho] using Equiv.sum_comp R.rho (fun d => v (R.vertOf d) * q (left R d))
  rw [shift,← sum_fiberwise univ (left R)]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun d t => by rw [(mem_filter.mp t).2]

theorem read_face (p : V ⊕ E → K) (v : V → K) (h : Reads R (positions R p) v) :
    FaceLaw R v := by
  intro a
  let q : OrbitFace R → K := fun b => if b = a then 1 else 0
  have k := difference R p q
  rw [collect R _ _ h] at k
  simpa [q] using k

include sph in
/-- Euler accounts for all the relations. The same edge value is used
on its two sides. There is a single additive constant per vertex. -/
theorem lift (x : R.D → K) (v : V → K) (h : Reads R x v) (z : FaceLaw R v) :
    ∃ p, positions R p = x := by
  have size : Fintype.card R.D + 2 ≤ Fintype.card (V ⊕ E) + Fintype.card (OrbitFace R) := by
    rw [Fintype.card_sum]
    have e := sph.spherical.euler
    have d := R.card_darts_eq_twice_card_edges
    omega
  apply HexTurn.Net.realize (positions R) (sides R)
    (kernel_left R sph) (kernel_right R sph) size (difference R) x
  intro q
  rw [collect R x v h]
  exact sum_eq_zero fun a _ => by rw [z a,zero_mul]

end Net

end
end FourColor.Augment.Local.Sign
