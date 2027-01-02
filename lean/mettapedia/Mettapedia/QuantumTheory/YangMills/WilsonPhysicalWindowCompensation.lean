import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegularNormalization
import Mettapedia.QuantumTheory.YangMills.WilsonPatchGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure

/-!
# Physical cutoff compensation for Wilson integration windows

The frozen cell cutoff uses the six positive plaquettes at its base.
For any center field, a bad cutoff with no marked angular failure among
its link reads requires a center plaquette chord at least `θ/4`, provided
unmarked link chords relative to the center are at most `θ/16`.
The pointwise product estimate splits the cost between center curvature
and a supplied angular failure price. It permits intersecting cell
supports and counts each failed link only once in the angular price.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonPhysicalWindowCompensation

open StrongCouplingCrossing (Site Link Plaquette support linkAt holonomy)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonCoordinates (quaternion norm_quaternion_sub_one_sq)
open WilsonGeneratedRegularNormalization (plaquetteGood plaquetteGood_bounds plaquetteGood_one)

def cellPlaquettes {n : ℕ} (x : Site 4 n) : Finset (Plaquette 4 n) :=
  univ.filter (fun p => p.1 = x)

def cellBad {n : ℕ} (θ : ℝ) (x : Site 4 (doubleIndex n))
    (U : Field (doubleIndex n)) : ℝ :=
  1 - ∏ p ∈ cellPlaquettes x, plaquetteGood θ p U

def faceChord {n : ℕ} (p : Plaquette 4 n) (U : Field n) : ℝ :=
  ‖quaternion (holonomy (fun i => U (linkAt p i))) - 1‖

def centerCurvature {n : ℕ} (x : Site 4 n) (W : Field n) : ℝ :=
  ∑ p ∈ cellPlaquettes x, faceChord p W ^ 2

/-- Bases of actual plaquettes incident to at least one failed link. -/
def incidentCells {n : ℕ} (failed : Finset (Link 4 n)) : Finset (Site 4 n) :=
  (WilsonPatchGeometry.incident failed).image Prod.fst

lemma card_incidentCells_le {n : ℕ} (failed : Finset (Link 4 n)) :
    (incidentCells failed).card ≤ 64 * failed.card := by
  calc
    _ ≤ (WilsonPatchGeometry.incident failed).card := card_image_le
    _ ≤ _ := by
      simpa [mul_comm] using WilsonPatchGeometry.card_incident_le failed

lemma cellBad_bounds {n : ℕ} (θ : ℝ) (x : Site 4 (doubleIndex n))
    (U : Field (doubleIndex n)) : 0 ≤ cellBad θ x U ∧ cellBad θ x U ≤ 1 := by
  have hn (p : Plaquette 4 (doubleIndex n)) := (plaquetteGood_bounds θ p U).1
  have hu (p : Plaquette 4 (doubleIndex n)) := (plaquetteGood_bounds θ p U).2
  exact ⟨sub_nonneg.mpr (prod_le_one₀ (fun p _ => hn p) (fun p _ => hu p)),
    sub_le_self _ (prod_nonneg (fun p _ => hn p))⟩

lemma half_threshold_of_cellBad_ne_zero {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (x : Site 4 (doubleIndex n)) (U : Field (doubleIndex n))
    (hbad : cellBad θ x U ≠ 0) :
    ∃ p ∈ cellPlaquettes x, θ / 2 < faceChord p U := by
  by_contra! h
  have he : ∏ p ∈ cellPlaquettes x, plaquetteGood θ p U = 1 := by
    apply prod_eq_one
    intro p hp
    apply plaquetteGood_one hθ
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (h p hp)
    change ‖quaternion (holonomy (fun i => U (linkAt p i))) - 1‖ ^ 2 ≤ (θ / 2) ^ 2 at hs
    rw [norm_quaternion_sub_one_sq] at hs
    nlinarith only [hs]
  exact hbad (by simp [cellBad, he])

/-- A specific half-threshold witness is paid by the center whenever its
base avoids all failed-link incidences. The holonomy retains its order. -/
theorem centerCurvature_lower_of_witness {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (U W : Field (doubleIndex n)) (failed : Finset (Link 4 (doubleIndex n)))
    (hnear : ∀ e ∉ failed, ‖quaternion (U e) - quaternion (W e)‖ ≤ θ / 16)
    {x : Site 4 (doubleIndex n)} (hx : x ∉ incidentCells failed)
    {p : Plaquette 4 (doubleIndex n)} (hp : p ∈ cellPlaquettes x)
    (hw : θ / 2 ≤ faceChord p U) : θ ^ 2 / 16 ≤ centerCurvature x W := by
  have he (i : Fin 4) : linkAt p i ∉ failed := by
    intro hi
    apply hx
    have hp' : p ∈ WilsonPatchGeometry.incident failed :=
      WilsonPatchGeometry.mem_incident.mpr ⟨_, hi, mem_image_of_mem _ (mem_univ i)⟩
    exact mem_image.mpr ⟨p, hp', (mem_filter.mp hp).2⟩
  have hd := WilsonRegionalSourceErasure.holonomy_distance
    (fun i => U (linkAt p i)) (fun i => W (linkAt p i))
  simp only [WilsonRegionalMinimum.chordDistance] at hd
  have hsum : (∑ i : Fin 4, ‖quaternion (U (linkAt p i)) - quaternion (W (linkAt p i))‖)
      ≤ θ / 4 := by
    calc
      _ ≤ ∑ _i : Fin 4, θ / 16 := sum_le_sum (fun i _ => hnear _ (he i))
      _ = _ := by simp; ring
  have hchord : faceChord p U ≤ θ / 4 + faceChord p W := by
    let u := quaternion (holonomy (fun i => U (linkAt p i)))
    let w := quaternion (holonomy (fun i => W (linkAt p i)))
    have hd' : ‖u - w‖ ≤ θ / 4 := le_trans hd hsum
    change ‖u - 1‖ ≤ θ / 4 + ‖w - 1‖
    calc
      _ = ‖(u - w) + (w - 1)‖ := congrArg norm (by abel)
      _ ≤ ‖u - w‖ + ‖w - 1‖ := norm_add_le (u - w) (w - 1)
      _ ≤ _ := add_le_add_left hd' ‖w - 1‖
  have hcenter : θ / 4 ≤ faceChord p W := by linarith only [hchord, hw]
  calc
    _ = (θ / 4) ^ 2 := by ring
    _ ≤ faceChord p W ^ 2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hcenter
    _ ≤ centerCurvature x W := single_le_sum (fun q _ => sq_nonneg (faceChord q W)) hp

def compensatedBad {n : ℕ} (v θ : ℝ) (x : Site 4 (doubleIndex n))
    (U W : Field (doubleIndex n)) : ℝ :=
  Real.exp (-v * centerCurvature x W) * cellBad θ x U

/-- The same supplied angular-failure price pays overlapping physical marks
and leaves half its exponent for the angular windows themselves. -/
theorem angular_price_mul_prod_compensatedBad_le {n : ℕ} {v θ a : ℝ}
    (hv : 0 ≤ v) (hθ : 0 < θ) (ha : 0 ≤ a)
    (U W : Field (doubleIndex n)) (failed : Finset (Link 4 (doubleIndex n)))
    (marks : Finset (Site 4 (doubleIndex n)))
    (hnear : ∀ e ∉ failed, ‖quaternion (U e) - quaternion (W e)‖ ≤ θ / 16) :
    Real.exp (-a * failed.card) * ∏ x ∈ marks, compensatedBad v θ x U W ≤
      Real.exp (-(min (a / 128) (v * θ ^ 2 / 16)) * marks.card - (a / 2) * failed.card) := by
  classical
  let I := incidentCells failed
  let b := v * θ ^ 2 / 16
  have hb : 0 ≤ b := by positivity
  have hval (x : Site 4 (doubleIndex n)) :
      compensatedBad v θ x U W ≤ Real.exp (if x ∈ I then 0 else -b) := by
    have hc : 0 ≤ centerCurvature x W := sum_nonneg (fun p _ => sq_nonneg (faceChord p W))
    split_ifs with hx
    · rw [Real.exp_zero, compensatedBad]
      calc
        _ ≤ Real.exp (-v * centerCurvature x W) * 1 :=
          mul_le_mul_of_nonneg_left (cellBad_bounds θ x U).2 (Real.exp_nonneg _)
        _ ≤ 1 := by
          rw [mul_one]
          exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hv hc])
    · by_cases hzero : cellBad θ x U = 0
      · simp [compensatedBad, hzero, Real.exp_nonneg]
      obtain ⟨p, hp, hw⟩ := half_threshold_of_cellBad_ne_zero hθ x U hzero
      have hh := centerCurvature_lower_of_witness hθ U W failed hnear hx hp hw.le
      rw [compensatedBad]
      calc
        _ ≤ Real.exp (-v * centerCurvature x W) * 1 :=
          mul_le_mul_of_nonneg_left (cellBad_bounds θ x U).2 (Real.exp_nonneg _)
        _ ≤ Real.exp (-b) := by
          rw [mul_one]
          exact Real.exp_le_exp.mpr (by
            dsimp [b]
            nlinarith only [mul_le_mul_of_nonneg_left hh hv])
  have hprod := prod_le_prod₀ (s := marks)
    (fun x _ => mul_nonneg (Real.exp_nonneg _) (cellBad_bounds θ x U).1) (fun x _ => hval x)
  have hsum : (∑ x ∈ marks, if x ∈ I then (0 : ℝ) else -b) =
      -b * ((marks \ I).card : ℝ) := by
    have he (x : Site 4 (doubleIndex n)) :
        (if x ∈ I then (0 : ℝ) else -b) = if x ∉ I then -b else 0 := by
      by_cases hx : x ∈ I <;> simp [hx]
    simp_rw [he]
    rw [← sum_filter]
    have hf : marks.filter (fun x => x ∉ I) = marks \ I := by ext x; simp
    rw [hf]
    simp [mul_comm]
  rw [← Real.exp_sum, hsum] at hprod
  refine (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcard : (marks.card : ℝ) ≤ ((marks \ I).card : ℝ) + 64 * (failed.card : ℝ) := by
    have hi := (card_le_card (inter_subset_right : marks ∩ I ⊆ I)).trans (card_incidentCells_le failed)
    exact_mod_cast (card_sdiff_add_card_inter marks I).symm.le.trans (Nat.add_le_add_left hi _)
  let k := min (a / 128) b
  have hk : 0 ≤ k := le_min (by positivity) hb
  have h1 := mul_le_mul_of_nonneg_left hcard hk
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (a / 128) b)
    (show (0 : ℝ) ≤ ((marks \ I).card : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (min_le_left (a / 128) b)
    (show (0 : ℝ) ≤ (failed.card : ℝ) by positivity)
  change -a * failed.card + -b * ((marks \ I).card : ℝ) ≤ -k * marks.card - (a / 2) * failed.card
  nlinarith only [h1, h2, h3]

end Mettapedia.QuantumTheory.YangMills.WilsonPhysicalWindowCompensation
