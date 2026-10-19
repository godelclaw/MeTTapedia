import MettapediaNS.CIVWeakCoordinateGradient
import CKN.Foundation.Sobolev.WeakDerivative

/-!
# The original fluid and the imported weak-gradient predicate

These adapters use Scott Armstrong and Vlad Vicol's `CKN.HasWeakGradientOn`
for the same physical velocity and derivative identified by
`CIVWeakCoordinateGradient`. No change of velocity, derivative or terminal
regularity is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Mettapedia.FluidDynamics.NavierStokes.CIVImportedWeakGradient
open MeasureTheory Set Filter
open Mettapedia.FluidDynamics.NavierStokes
open CIVCoordinateGradient CIVInnerBallGradient CIVWeakCoordinateGradient
open _root_.NavierStokes.ProblemStatement (VelocityField)
open scoped ContDiff Topology

theorem original_ckn_test_identity {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r) (i : Fin 3) :
    CKN.HasWeakGradientOn (coordinateBall ρ)
      (fun x => coordinateVelocity (fun y => u (t, y)) x i)
      (fun x j => coordinateGradient (fun y => u (t, y)) x i j) := by
  intro j φ hφ hc hs
  simpa only [CKN.basisVec] using
    original_coordinate_test_identity hu ht hρ hρr hφ hc hs i j

theorem original_ckn_gradient_unique {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r)
    {D : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hD : ∀ i j, LocallyIntegrableOn (fun x => D x i j) (coordinateBall ρ) volume)
    (hweak : ∀ i : Fin 3, CKN.HasWeakGradientOn (coordinateBall ρ)
      (fun x => coordinateVelocity (fun y => u (t, y)) x i) (fun x => D x i)) :
    D =ᵐ[volume.restrict (coordinateBall ρ)] coordinateGradient (fun y => u (t, y)) := by
  apply original_coordinate_gradient_unique hu ht hρ hρr hD
  intro i j φ hφ hc hs
  simpa only [CKN.basisVec] using hweak i j φ hφ hc hs

theorem original_ckn_cylinder_decay {u : VelocityField} {a₀ a r ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (ha0 : a < 0) (hρ : 0 < ρ) (hρr : ρ < r)
    {D : ((Fin 3 → ℝ) × ℝ) → Fin 3 → Fin 3 → ℝ}
    (hD : MemLp D 2 (volume.restrict (coordinateBall ρ ×ˢ Ioo a 0)))
    (hweak : ∀ i : Fin 3, ∀ᵐ t ∂volume.restrict (Ioo a 0),
      CKN.HasWeakGradientOn (coordinateBall ρ)
        (fun x => coordinateVelocity (fun y => u (t, y)) x i) (fun x => D (x, t) i))
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
      ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) (𝓝[>] 0) (𝓝 0) := by
  apply original_weak_gradient_cylinder_decay hu ha ha0 hρ hρr hD
  have hw : ∀ᵐ t ∂volume.restrict (Ioo a 0), ∀ i : Fin 3,
      CKN.HasWeakGradientOn (coordinateBall ρ)
        (fun x => coordinateVelocity (fun y => u (t, y)) x i) (fun x => D (x, t) i) := by
    simpa only [ae_all_iff] using hweak
  · filter_upwards [hw] with t ht
    intro i j φ hφ hc hs
    simpa only [CKN.basisVec] using ht i j φ hφ hc hs
  · exact hdecay

end Mettapedia.FluidDynamics.NavierStokes.CIVImportedWeakGradient
