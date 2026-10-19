import MettapediaNS.CIVRawDerivativeLimit
import MettapediaNS.CIVRawDriftWeakLimit
import MettapediaNS.CIVDriftSobolevLimit

/-!
# Common spatial weak-derivative slices of the actual joint limits

The existing drift coordinates and their constructed derivative matrix
are packaged for the established countable-test reconstruction. A single
set of good times handles every spatial direction and every supported
smooth test. The cylinder cover and all uniform bounds remain explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftSobolevLimit

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPartialDiffusion
open CIVDriftCompactness (Coordinate direction)
open CIVDriftReconstruction (vector derivative)
open scoped Topology ContDiff NNReal

/-- The value observations stay those of the existing drift. The new
matrix occupies only its genuine derivative slots. -/
def observations (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ)
    (i : Coordinate × Option Coordinate) : (ℝ × LiftSpace) → ℝ :=
  match i.2 with
  | none => a (some i.1)
  | some j => g i.1 j

theorem observations_measurable {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    {g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, Measurable (a (some i))) (hg : ∀ i j, Measurable (g i j))
    (i : Coordinate × Option Coordinate) : Measurable (observations a g i) := by
  cases hi : i.2 with
  | none => simpa only [observations, hi] using ha i.1
  | some j => simpa only [observations, hi] using hg i.1 j

/-- The SAME drift and derivative matrix have a common set of good
times for all spatial tests. No independent Sobolev representative or
separate good-time set is postulated for each direction/test. -/
theorem ae_hasWeakFDeriv_of_joint_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set LiftSpace)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set LiftSpace, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    {g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, Measurable (a (some i))) (hg : ∀ i j, Measurable (g i j))
    (A C : ℕ → ℝ≥0)
    (hab : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |a (some i) p| ≤ A k)
    (hgb : ∀ k i j, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |g i j p| ≤ C k)
    (hw : ∀ k i j (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
      (∫ p in J k ×ˢ K k, a (some i) p * directional (direction j) Φ p) =
        -(∫ p in J k ×ˢ K k, g i j p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I,
      CIVSobolevRepresentative.HasWeakFDeriv
        (fun x => CIVRawDriftWeakLimit.limitDrift a (t, x))
        (fun x => derivative (fun i j => g i j (t, x))) volume := by
  let D (k : ℕ) (i : Coordinate × Option Coordinate) : ℝ≥0 :=
    match i.2 with | none => A k | some _ => C k
  have hb (k : ℕ) (i : Coordinate × Option Coordinate) :
      ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |observations a g i p| ≤ D k i := by
    cases hi : i.2 with
    | none => simpa only [observations, D, hi] using hab k i.1
    | some j => simpa only [observations, D, hi] using hgb k i.1 j
  have hh := CIVDriftReconstruction.ae_hasWeakFDeriv_of_drift_limits hI J Ik K hIk hJ hK hIJ hcover
    (observations a g) (observations_measurable ha hg) D hb
    (fun k i j Φ hΦ hc hs => by simpa only [observations] using hw k i j Φ hΦ hc hs)
  simpa only [observations, CIVRawDriftWeakLimit.limitDrift] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftSobolevLimit
