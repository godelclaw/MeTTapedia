import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLocalStability
import Mettapedia.ProbabilityTheory.FiniteWitnesses

/-!
# A cubic correction for the normalized dyadic Wilson block

Compare each transported fine plaquette chord to one quarter of the
actual output chord. The square of the difference measures both spatial
variation and the defect in the change of scale. Two neighboring output
faces have a common fine sample, even across a boundary of the selected
region. This controls the first variation against the soft kernel error.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section

open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration WilsonBlockGauge
open WilsonCovariantEnergy WilsonActionTaylor WilsonWeightedAction SU2WilsonAveragedStability
open MaxwellAveragedBlock (cellPoint cellOffset Cell)

variable {n : ℕ}

private def bit (μ : Fin 4) : Cell 4 := fun ν => if ν = μ then 1 else 0

private lemma cellPoint_bit (x : Site 4 n) (μ : Fin 4) :
    cellPoint x (bit μ) = doubleSite x + step μ := by
  refine congrArg (doubleSite x + ·) ?_
  ext i
  simp [cellOffset,bit,step,apply_ite Fin.val]

private lemma cellPoint_zero (x : Site 4 n) : cellPoint x 0 = doubleSite x := by
  have h : (cellOffset 0 : Site 4 (doubleIndex n)) = 0 := by ext; simp [cellOffset]
  rw [MaxwellAveragedBlock.cellPoint,h,add_zero]

private lemma connector_bit {E : Type*} [Group E] (U : Link 4 (doubleIndex n) → E)
    (x : Site 4 n) (μ : Fin 4) : connector U x (bit μ) = U (doubleSite x,μ) := by
  have h : directions (bit μ) = [μ] := by fin_cases μ <;> decide
  rw [connector,h]
  simp [walk]

private lemma connector_zero {E : Type*} [Group E] (U : Link 4 (doubleIndex n) → E)
    (x : Site 4 n) : connector U x 0 = 1 := by
  rw [connector, show directions 0 = [] by decide]
  rfl

def source (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) : Plaquette 4 (doubleIndex n) :=
  rectangleSource (cellPoint p.1 b) p.2 j

/-- The selected upper tile of the lower rectangle is the initial
tile of the next one, in the frame of the straight two-link product. -/
theorem shared_tile {E : Type*} [Group E] (U : Link 4 (doubleIndex n) → E)
    (x : Site 4 n) (a : Plane 4) (μ : Fin 4) (hμ : μ = a.1.1 ∨ μ = a.1.2) :
    ∃ j : Fin 4, source (x,a) (bit μ) j = source (x+step μ,a) 0 1 ∧
      transportedFace U (x,a) (bit μ) j =
        blockField U (x,μ) * transportedFace U (x+step μ,a) 0 1 * (blockField U (x,μ))⁻¹ := by
  rcases hμ with rfl | rfl
  · refine ⟨0, ?_⟩
    simp [source,transportedFace,rectangleFace,cellPoint_bit,cellPoint_zero,connector_zero,
      connector_bit,rectangleSource,rectangleTransport,blockField,blockEdge,← add_assoc,mul_assoc]
  · refine ⟨3, ?_⟩
    simp [source,transportedFace,rectangleFace,cellPoint_bit,cellPoint_zero,connector_zero,
      connector_bit,rectangleSource,rectangleTransport,blockField,blockEdge,← add_assoc,mul_assoc]

variable (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    (P : Finset (Plaquette 4 (doubleIndex n))) (H : Finset (Plaquette 4 n))

def mask (H : Finset (Plaquette 4 n)) (p : Plaquette 4 n) : ℝ := if p ∈ H then 1 else 0

lemma mask_nonneg (p : Plaquette 4 n) : 0 ≤ mask H p := by simp [mask]; split <;> norm_num

def sample (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) : ℍ :=
  if source p b j ∈ P then quaternion (transportedFace U p b j) - 1 else 0

def output (p : Plaquette 4 n) : ℍ := mask H p • plaquetteChord V p

def loss (p : Plaquette 4 n) : ℝ :=
  ∑ b : PathIndex, ∑ j : Fin 4, ‖sample U P p b j - (1/4:ℝ) • output V H p‖^2

lemma loss_nonneg (p : Plaquette 4 n) : 0 ≤ loss U V P H p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma loss_single (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) :
    ‖output V H p - (4:ℝ) • sample U P p b j‖^2 ≤ 16 * loss U V P H p := by
  have le : ‖sample U P p b j - (1/4:ℝ) • output V H p‖^2 ≤ loss U V P H p :=
    le_trans (single_le_sum (f := fun i => ‖sample U P p b i - (1/4:ℝ) • output V H p‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
      (single_le_sum (f := fun e => ∑ i, ‖sample U P p e i - (1/4:ℝ) • output V H p‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ b))
  rw [norm_sub_rev,show (4:ℝ) • sample U P p b j - output V H p =
    (4:ℝ) • (sample U P p b j - (1/4:ℝ) • output V H p) by module, norm_smul,mul_pow]
  norm_num
  linarith only [le]

private def turn (v : SU2) (x : ℍ) := star (quaternion v) * x * quaternion v

private lemma norm_turn (v : SU2) (x : ℍ) : ‖turn v x‖ = ‖x‖ := by
  simp [turn,norm_mul]

private lemma turn_chord (v w : SU2) :
    turn v (quaternion w - 1) = quaternion (v⁻¹*w*v) - 1 := by
  have h : star (quaternion v) * quaternion v = 1 := by
    rw [← SU2WilsonAveragedLinearization.quaternion_inv_star, ← quaternion_mul, inv_mul_cancel]
    simp
  simp only [turn, mul_sub, sub_mul, mul_one, h, quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star]

private lemma turn_sub (v w : SU2) (x : ℍ) :
    ‖turn v x - turn w x‖ ≤ 2 * ‖quaternion v - quaternion w‖ * ‖x‖ := by
  unfold turn
  rw [show star (quaternion v) * x * quaternion v - star (quaternion w) * x * quaternion w =
      star (quaternion v - quaternion w) * x * quaternion v +
        star (quaternion w) * x * (quaternion v - quaternion w) by
        simp only [star_sub,sub_mul,mul_sub]; abel]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul,Quaternion.norm_star,norm_quaternion]
  ring

private lemma turn_samples (x : Site 4 n) (a : Plane 4) (μ : Fin 4)
    (hμ : μ = a.1.1 ∨ μ = a.1.2) :
    ∃ j : Fin 4, turn (blockField U (x,μ)) (sample U P (x,a) (bit μ) j) =
      sample U P (x+step μ,a) 0 1 := by
  obtain ⟨j,hq,ht⟩ := shared_tile U x a μ hμ
  refine ⟨j, ?_⟩
  rw [sample,sample,hq,ht]
  split
  · rw [turn_chord]
    rw [mul_assoc (blockField U (x,μ)) _ (blockField U (x,μ))⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  · simp [turn]

private lemma loss_edge (x : Site 4 n) (a : Plane 4) (μ : Fin 4)
    (hμ : μ = a.1.1 ∨ μ = a.1.2) :
    ‖output V H (x+step μ,a) - turn (V (x,μ)) (output V H (x,a))‖^2 ≤
      64 * (loss U V P H (x+step μ,a) + loss U V P H (x,a)) +
      16 * ‖quaternion (blockField U (x,μ)) - quaternion (V (x,μ))‖^2 *
        ‖output V H (x,a)‖^2 := by
  obtain ⟨j,he⟩ := turn_samples U P x a μ hμ
  let z := output V H (x,a)
  let r := output V H (x+step μ,a)
  let w := blockField U (x,μ)
  let f := sample U P (x,a) (bit μ) j
  let g := sample U P (x+step μ,a) 0 1
  let v := V (x,μ)
  have hc : ‖(4:ℝ) • g - turn w z‖ = ‖z - (4:ℝ) • f‖ := by
    rw [norm_sub_rev, ← norm_turn w (z - _), show g = turn w f from he.symm]
    simp only [turn,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
  have hb : ‖r - turn v z‖ ≤
      ‖r - (4:ℝ) • g‖ + ‖z - (4:ℝ) • f‖ + 2 * ‖quaternion w - quaternion v‖ * ‖z‖ := by
    rw [← hc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (turn w z) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) (turn_sub _ _ _))
  have hs : ∀ a b c : ℝ, (a+b+c)^2 ≤ 4*(a^2+b^2)+4*c^2 :=
    fun a b c => by nlinarith only [sq_nonneg (a-b),sq_nonneg (a+b-c),sq_nonneg c]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ((hs _ _ _).trans ?_)
  rw [mul_pow,mul_pow]
  have h₁ : ‖r - (4:ℝ) • g‖^2 ≤ 16 * loss U V P H (x+step μ,a) :=
    loss_single U V P H _ _ _
  have h₂ : ‖z - (4:ℝ) • f‖^2 ≤ 16 * loss U V P H (x,a) :=
    loss_single U V P H _ _ _
  dsimp only [v,w,z,r] at *
  linarith only [h₁,h₂]

local notation "polarLink" => SU2WilsonAveragedJets.block

/-- This quantity uses the actual kernel discrepancy on the four links. -/
def noise (p : Plaquette 4 n) := ∑ j : Fin 4, softGap V U (linkAt p j)

lemma noise_nonneg (p : Plaquette 4 n) : 0 ≤ noise U V p :=
  sum_nonneg fun _ _ => softGap_nonneg _ _ _

private lemma straight_error (l : Link 4 n) :
    ‖quaternion (blockField U l) - quaternion (V l)‖^2 ≤
      4 * (meanDefect U l + softGap V U l) := by
  let m := mean U l
  let w := blockField U l
  let v := V l
  have hn : ‖m‖ ≤ 1 := norm_mean_le U _
  have hv : ‖m - quaternion v‖^2 ≤ 2*softGap V U l + (1-‖m‖)^2 := by
    rw [norm_sub_rev,norm_sub_sq_real,norm_quaternion]
    change 1^2 - 2*inner ℝ (quaternion v) m + ‖m‖^2 ≤
      2*(‖m‖-inner ℝ (quaternion v) m)+(1-‖m‖)^2
    exact le_of_eq (by ring)
  have he : ‖quaternion w - quaternion v‖^2 + ‖(2:ℕ) • m - quaternion w - quaternion v‖^2 =
      2*‖quaternion w-m‖^2 + 2*‖m-quaternion v‖^2 := by
    rw [show (2:ℕ) • m - quaternion w - quaternion v =
      (m-quaternion v)-(quaternion w-m) by module,
      show quaternion w - quaternion v = (m-quaternion v)+(quaternion w-m) by abel,
      norm_sub_sq_real (m-_) (quaternion w-_), norm_add_sq_real]
    ring
  have hw' : ‖quaternion w - m‖^2 + (1-‖m‖)^2 ≤ 2 * meanDefect U l := by
    rw [norm_sub_sq_real,norm_quaternion]
    change 1^2 - 2*inner ℝ (quaternion w) m + ‖m‖^2 + (1-‖m‖)^2 ≤ 2*(1-inner ℝ (quaternion w) m)
    nlinarith only [hn,norm_nonneg m]
  change ‖quaternion w - quaternion v‖^2 ≤ _
  linarith only [he,hv,hw',sq_nonneg ‖(2:ℕ) • m - quaternion w - quaternion v‖]

def contact (p : Plaquette 4 n) : ℝ :=
  ∑ j : Fin 4, ‖quaternion (polarLink U (linkAt p j)) - quaternion (V (linkAt p j))‖^2

private lemma contact_le (p : Plaquette 4 n) :
    contact U V p ≤ 4 * noise U V p + 64 * potentialCubic (defectBudget U p) := by
  have hd := defectBudget_nonneg U p
  have hc : ∀ j, ‖quaternion (polarLink U (linkAt p j)) - quaternion (V (linkAt p j))‖^2 ≤
      4 * softGap V U (linkAt p j) + 16 * potentialCubic (defectBudget U p) := by
    intro j
    let l := linkAt p j
    by_cases h : (1/2:ℝ) ≤ ‖mean U l‖
    · have he := SU2WilsonAveragedJets.soft_link_identity (V l) (mean U l)
      change softGap V U l = (‖mean U l‖ / 2) *
        ‖quaternion (V l) - quaternion (polarLink U l)‖^2 at he
      rw [norm_sub_rev]
      change ‖quaternion (V l) - quaternion (polarLink U l)‖^2 ≤ 4 * softGap V U l + _
      nlinarith only [he, potentialCubic_nonneg hd, mul_le_mul_of_nonneg_right h
        (sq_nonneg ‖quaternion (V l) - quaternion (polarLink U l)‖)]
    · have hh : (1/2:ℝ) ≤ defectBudget U p := by
        have h₁ := (abs_le.mp
          (SU2WilsonAveragedKernel.abs_pairing_le (blockField U l) (mean U l))).2
        have h₂ : (1/2:ℝ) ≤ meanDefect U l := by
          rw [meanDefect]
          linarith only [h₁,not_le.mp h]
        exact h₂.trans (single_le_sum (f := fun i => meanDefect U (linkAt p i))
          (fun _ _ => meanDefect_nonneg U _) (mem_univ j))
      have hs : (1/2:ℝ) ≤ Real.sqrt (defectBudget U p) :=
        Real.le_sqrt_of_sq_le (by linarith only [hh])
      have he := norm_sub_le (quaternion (polarLink U l)) (quaternion (V l))
      rw [norm_quaternion,norm_quaternion] at he
      unfold potentialCubic
      change ‖quaternion (polarLink U l) - quaternion (V l)‖^2 ≤ 4 * softGap V U l + _
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,softGap_nonneg V U l,
        mul_le_mul hh hs (by norm_num) hd]
  have h := sum_le_sum (s := univ) (fun j _ => hc j)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold contact noise
  linarith only [h]

private lemma chord_le_two (p : Plaquette 4 n) : ‖plaquetteChord V p‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  norm_num

private lemma absorb {z d : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) :
    z * d ≤ z^3 + potentialCubic d := by
  unfold potentialCubic
  rcases le_total z (Real.sqrt d) with h|h
  · rw [mul_comm z]
    exact (mul_le_mul_of_nonneg_left h hd).trans (le_add_of_nonneg_left (by positivity))
  · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg d) h 2
    rw [Real.sq_sqrt hd] at hh
    exact (mul_le_mul_of_nonneg_left hh hz).trans (by
      rw [←pow_succ']
      exact le_add_of_nonneg_right (by positivity))

def error (p : Plaquette 4 n) : ℝ :=
  ‖output V H p‖^3 + mask H p * (potentialCubic (defectBudget U p) +
    potentialCubic (sourceBudget U p) + noise U V p)

lemma error_nonneg (p : Plaquette 4 n) : 0 ≤ error U V H p :=
  add_nonneg (by positivity) (mul_nonneg (mask_nonneg H p)
    (add_nonneg (add_nonneg (potentialCubic_nonneg (defectBudget_nonneg U p))
      (potentialCubic_nonneg (sourceBudget_nonneg U p))) (noise_nonneg U V p)))

lemma contact_error (p : Plaquette 4 n) :
    mask H p * contact U V p ≤ 64 * error U V H p := by
  have h : contact U V p ≤ 64 * (potentialCubic (defectBudget U p) +
      potentialCubic (sourceBudget U p) + noise U V p) := by
    linarith only [contact_le U V p,noise_nonneg U V p,
      potentialCubic_nonneg (sourceBudget_nonneg U p)]
  unfold error
  linarith only [mul_le_mul_of_nonneg_left h (mask_nonneg H p),
    pow_nonneg (norm_nonneg (output V H p)) 3]

private lemma frame_cost (p : Plaquette 4 n) (j : Fin 4) :
    ‖quaternion (blockField U (linkAt p j)) - quaternion (V (linkAt p j))‖^2 *
      ‖output V H p‖^2 ≤ 16 * error U V H p := by
  by_cases hp : p ∈ H
  · have hd : meanDefect U (linkAt p j) ≤ defectBudget U p :=
      single_le_sum (f := fun k => meanDefect U (linkAt p k))
        (fun _ _ => meanDefect_nonneg U _) (mem_univ j)
    have hn : softGap V U (linkAt p j) ≤ noise U V p :=
      single_le_sum (f := fun k => softGap V U (linkAt p k))
        (fun _ _ => softGap_nonneg V U _) (mem_univ j)
    have hl := (straight_error U V (linkAt p j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hd hn) (by norm_num))
    have hz := chord_le_two V p
    have hc := absorb (norm_nonneg (plaquetteChord V p)) (defectBudget_nonneg U p)
    have hb := mul_le_mul_of_nonneg_right hz
      (mul_nonneg (norm_nonneg (plaquetteChord V p)) (defectBudget_nonneg U p))
    have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (noise_nonneg U V p)
    simp only [error,output,mask,ite_true,hp,one_smul,one_mul]
    linarith only [hb,ha,hc,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖plaquetteChord V p‖),
      pow_nonneg (norm_nonneg (plaquetteChord V p)) 3,
      potentialCubic_nonneg (defectBudget_nonneg U p),potentialCubic_nonneg (sourceBudget_nonneg U p)]
  · simp [output,mask,hp,error]

private lemma edge_force (x : Site 4 n) (a : Plane 4) (μ : Fin 4)
    (hμ : μ = a.1.1 ∨ μ = a.1.2) :
    ‖weightedBackwardCurvature V (fun y => mask H (y,a)) x a.1.1 a.1.2 μ‖^2 ≤
      64 * (loss U V P H (x,a) + loss U V P H (x-step μ,a)) +
      256 * error U V H (x-step μ,a) := by
  let y := x - step μ
  have he := loss_edge U V P H y a μ hμ
  rw [show y + step μ = x from sub_add_cancel _ _] at he
  have ht : ‖quaternion (blockField U (y,μ)) - quaternion (V (y,μ))‖^2 *
      ‖output V H (y,a)‖^2 ≤ 16 * error U V H (y,a) := by
    rcases hμ with rfl|rfl
    · exact frame_cost U V H (y,a) 0
    · exact frame_cost U V H (y,a) 3
  have heq : weightedBackwardCurvature V (fun m => mask H (m,a)) x a.1.1 a.1.2 μ =
      (output V H (x,a) - turn (V (y,μ)) (output V H (y,a))).im := by
    have hu (z : Site 4 n) :
        plaquetteChord V (z,a) = quaternion (faceAlong V z a.1.1 a.1.2) - 1 :=
      congrArg (fun u => quaternion u - 1) (faceAlong_eq_holonomy V (z,a)).symm
    rw [output,output,hu,hu]
    have hm (r : ℝ) (v : SU2) (q : ℍ) : turn v (r • q) = r • turn v q := by
      simp only [turn,mul_smul_comm,smul_mul_assoc]
    rw [hm, turn_chord]
    simp only [weightedBackwardCurvature,Quaternion.im_sub,Quaternion.im_smul,Quaternion.im_one,
      sub_zero,y]
  rw [heq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_quaternion_im_le _) 2).trans (he.trans ?_)
  dsimp only [y] at *
  linarith only [ht]

private lemma pair_force (s t : ℍ) (a b : ℝ)
    (h : ‖s‖^2 ≤ 64 * (a + b)) :
    -2 * inner ℝ t s ≤ (a + b)/64 + 4096 * ‖t‖^2 := by
  have hi := (abs_le.mp (abs_real_inner_le_norm t s)).1
  nlinarith only [h, hi, sq_nonneg (4096 * ‖t‖ - ‖s‖)]

private def score (l : Link 4 n) := relativeScore (polarLink U l) (V l)

private lemma score_contact (p : Plaquette 4 n) (hp : p ∈ H) (i : Fin 4) :
    ‖score U V (linkAt p i)‖^2 ≤ 64 * error U V H p := by
  have he := contact_error U V H p
  rw [mask,ite_eq_left_iff.mpr (fun h => False.elim (h hp)),one_mul] at he
  refine (relativeScore_sq_le _ _).trans (le_trans ?_ he)
  exact single_le_sum (f := fun j =>
    ‖quaternion (polarLink U (linkAt p j)) - quaternion (V (linkAt p j))‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)

private lemma edge_payment (x : Site 4 n) (a : Plane 4) (μ ν : Fin 4)
    (hμ : (μ = a.1.1 ∧ ν = a.1.2) ∨ (μ = a.1.2 ∧ ν = a.1.1)) :
    -2 * inner ℝ (score U V (x,ν)) (weightedBackwardCurvature V
      (fun y => mask H (y,a)) x ν μ μ) ≤
      (loss U V P H (x,a) + loss U V P H (x-step μ,a)) / 64 +
      262145 * (error U V H (x,a) + error U V H (x-step μ,a)) := by
  have he := error_nonneg U V H (x,a)
  have he' := error_nonneg U V H (x-step μ,a)
  by_cases hh : (x,a) ∈ H ∨ (x-step μ,a) ∈ H
  · have hl : ‖score U V (x,ν)‖^2 ≤
        64 * (error U V H (x,a) + error U V H (x-step μ,a)) := by
      rcases hh with ha | ha
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he') (by norm_num))
        rcases hμ with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact score_contact U V H _ ha 3
        · exact score_contact U V H _ ha 0
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) (by norm_num))
        rcases hμ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simpa [linkAt] using score_contact U V H _ ha 1
        · simpa [linkAt] using score_contact U V H _ ha 2
    have hs : ‖weightedBackwardCurvature V (fun y => mask H (y,a)) x ν μ μ‖^2 ≤
        64 * (loss U V P H (x,a) + (loss U V P H (x-step μ,a) +
          4 * error U V H (x-step μ,a))) := by
      have h := edge_force U V P H x a μ (hμ.imp And.left And.left)
      rcases hμ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [weightedBackwardCurvature_swap V _ _ a.1.1 a.1.2,norm_neg]
        linarith only [h]
      · linarith only [h]
    linarith only [hl,pair_force _ (score U V (x,ν)) _ _ hs,he,he']
  · push Not at hh
    simp only [weightedBackwardCurvature,mask,hh.1,hh.2,ite_false,zero_smul,sub_zero,
      inner_zero_right,mul_zero]
    exact add_nonneg (div_nonneg (add_nonneg (loss_nonneg U V P H _)
      (loss_nonneg U V P H _)) (by norm_num)) (mul_nonneg (by norm_num) (add_nonneg he he'))

private lemma plane_payment (a : Plane 4) (μ ν : Fin 4)
    (hμ : (μ = a.1.1 ∧ ν = a.1.2) ∨ (μ = a.1.2 ∧ ν = a.1.1)) :
    -2 * (∑ x : Site 4 n, inner ℝ (score U V (x,ν)) (weightedBackwardCurvature V
      (fun y => mask H (y,a)) x ν μ μ)) ≤
      (∑ x, loss U V P H (x,a)) / 32 + 524290 * ∑ x, error U V H (x,a) := by
  have h := sum_le_sum (s := univ) (fun x _ => edge_payment U V P H x a μ ν hμ)
  simp only [← mul_sum, ← sum_div, sum_add_distrib] at h
  have e (f : Plaquette 4 n → ℝ) :
      ∑ x : Site 4 n, f (x-step μ,a) = ∑ x, f (x,a) := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-step μ : Site 4 n))
      (fun z => f (z,a))
  rw [e (loss U V P H), e (error U V H)] at h
  linarith only [h]

private def variation (p : Plaquette 4 n) :=
  plaquetteLeftDerivative (fun i => V (linkAt p i)) (fun i => score U V (linkAt p i))

private lemma variation_bound :
    -2 * (∑ p, mask H p * variation U V p) ≤
      (∑ p, loss U V P H p) / 16 + 1048580 * ∑ p, error U V H p := by
  have h (a : Plane 4) :
      -2 * (∑ x, mask H (x,a) * variation U V (x,a)) ≤
        (∑ x, loss U V P H (x,a)) / 16 + 1048580 * ∑ x, error U V H (x,a) := by
    unfold variation
    rw [sum_weighted_plaquetteDerivative_plane V (fun y => mask H (y,a)) (score U V) a]
    linarith only [plane_payment U V P H a _ _ (Or.inl ⟨rfl,rfl⟩),
      plane_payment U V P H a _ _ (Or.inr ⟨rfl,rfl⟩)]
  have he := sum_le_sum (s := univ) (fun a _ => h a)
  simp only [←mul_sum,sum_add_distrib,←sum_div] at he
  rw [sum_comm, sum_comm (f := fun a x => loss U V P H (x,a)),
    sum_comm (f := fun a x => error U V H (x,a))] at he
  simpa only [Plaquette, Fintype.sum_prod_type] using he

private lemma loop_contact (p : Plaquette 4 n) :
    ‖plaquetteChord (polarLink U) p - plaquetteChord V p‖^2 ≤ 4 * contact U V p := by
  let f := fun j => polarLink U (linkAt p j)
  let g := fun j => V (linkAt p j)
  have he := norm_product4_sub_le (oriented (fun i => quaternion (f i)))
    (oriented (fun i => quaternion (g i))) (by intro i; simp [norm_oriented])
      (by intro i; simp [norm_oriented])
  rw [product4_oriented,product4_oriented] at he
  simp_rw [norm_oriented_sub] at he
  rw [plaquetteChord,plaquetteChord,sub_sub_sub_cancel_right]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  simpa only [contact,f,g,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖quaternion (f i)-quaternion (g i)‖)

private lemma chord_identity (p : Plaquette 4 n) :
    2 * inner ℝ (plaquetteChord V p) (plaquetteChord V p - plaquetteChord (polarLink U) p)
      ≤ -2 * variation U V p + 8 * contact U V p := by
  have hc := loop_contact U V p
  have ha := plaquette_action_comparison_reverse
    (fun i => V (linkAt p i)) (fun i => polarLink U (linkAt p i))
  change SU2WilsonBlockIntegration.potential _ ≤ SU2WilsonBlockIntegration.potential _ - variation U V p + 2 * contact U V p at ha
  rw [norm_sub_sq_real,real_inner_comm] at hc
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  simp only [plaquetteChord,norm_quaternion_sub_one_sq] at hc ⊢
  linarith only [ha,hc]

private lemma polar_linear (p : Plaquette 4 n) :
    ‖plaquetteChord (polarLink U) p - sourceLinear U p‖ ≤
      4 * defectBudget U p + 4 * sourceBudget U p :=
  (norm_sub_le_norm_sub_add_norm_sub _ (coherentChord U p) _).trans
    (add_le_add (norm_blockChordError_le U p) (norm_coherent_linear_error_le U p))

private lemma compare_source (p : Plaquette 4 n) :
    2 * inner ℝ (output V H p) (output V H p - sourceLinear U p) ≤
      -2 * (mask H p * variation U V p) + 528 * error U V H p := by
  by_cases hp : p ∈ H
  · have hc := chord_identity U V p
    have hu := contact_error U V H p
    have h₀ := norm_nonneg (plaquetteChord V p)
    have ht := (real_inner_le_norm (plaquetteChord V p) _).trans
      (mul_le_mul_of_nonneg_left (polar_linear U p) h₀)
    rw [inner_sub_right] at ht hc
    have h₁ := absorb h₀ (defectBudget_nonneg U p)
    have h₂ := absorb h₀ (sourceBudget_nonneg U p)
    simp only [mask,hp,ite_true,one_mul,error,output,one_smul,inner_sub_right] at hu ⊢
    linarith only [hc,ht,hu,h₁,h₂,noise_nonneg U V p,
      potentialCubic_nonneg (defectBudget_nonneg U p),potentialCubic_nonneg (sourceBudget_nonneg U p)]
  · simp [output,mask,hp,error]

/-- Total squared or cubed chord length in a chosen set of plaquettes. -/
def moment (j : ℕ) := ∑ p ∈ H, ‖plaquetteChord V p‖^j

theorem moment_sq : moment V H 2 = 2 * ∑ p ∈ H,
    SU2WilsonBlockIntegration.potential (holonomy (fun i => V (linkAt p i))) := by
  simp only [moment,plaquetteChord,norm_quaternion_sub_one_sq,mul_sum]

lemma moment_nonneg (j : ℕ) : 0 ≤ moment V H j :=
  sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

private lemma sum_output {j : ℕ} (hj : j ≠ 0) : ∑ p, ‖output V H p‖^j = moment V H j := by
  have he (p : Plaquette 4 n) :
      ‖output V H p‖^j = if p ∈ H then ‖plaquetteChord V p‖^j else 0 := by
    by_cases h : p ∈ H <;> simp [h,mask,output,hj]
  simp [he,moment]

private lemma sample_norm (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) :
    ‖sample U P p b j‖ = if source p b j ∈ P then ‖plaquetteChord U (source p b j)‖ else 0 := by
  rw [sample]
  split
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [plaquetteChord,norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,potential_transportedFace]
    rfl
  · exact norm_zero

private lemma sum_sample {j : ℕ} (hj : j ≠ 0) :
    (∑ p, ∑ b, ∑ i, ‖sample U P p b i‖^j) = 4 * moment U P j := by
  have h := sum_rectangleSources (n := n)
    (fun q => if q ∈ P then ‖plaquetteChord U q‖^j else 0)
  simpa only [sample_norm,ite_pow,zero_pow hj,source,←sum_filter,
    filter_mem_eq_inter,univ_inter,moment] using h

private lemma split_squares (z : ℍ) (f : PathIndex → Fin 4 → ℍ) :
    ‖z‖^2 + (∑ b, ∑ j, ‖f b j - (1/4:ℝ) • z‖^2)/4 =
      (∑ b, ∑ j, ‖f b j‖^2)/4 +
        2 * inner ℝ z (z - average (fun b => ∑ j, f b j)) := by
  have h (b : PathIndex) (j : Fin 4) :
      ‖f b j - (1/4:ℝ) • z‖^2 = ‖f b j‖^2 - (1/2) * inner ℝ z (f b j) + ‖z‖^2/16 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,real_inner_comm]
    norm_num
    ring
  simp only [h,average,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
    inner_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  norm_num [PathIndex,Cell,Fintype.card_fun]
  ring

/-- All fine tiles of the selected output faces lie inside P. -/
def Covers : Prop := ∀ p ∈ H, ∀ b j, source p b j ∈ P

private lemma split_loss (h : Covers P H) (p : Plaquette 4 n) :
    ‖output V H p‖^2 + loss U V P H p / 4 =
      (∑ b, ∑ j, ‖sample U P p b j‖^2) / 4 +
        2 * inner ℝ (output V H p) (output V H p - sourceLinear U p) := by
  unfold loss
  rw [split_squares]
  by_cases hp : p ∈ H
  · have he (b : PathIndex) (j : Fin 4) :
        sample U P p b j = quaternion (transportedFace U p b j) - 1 := by
      simp only [sample,h p hp b j,ite_true]
    simp only [he,sourceLinear]
  · simp [output,mask,hp]

theorem quadratic_balance (h : Covers P H) :
    moment V H 2 + (∑ p, loss U V P H p) / 8 ≤
      moment U P 2 + 1049108 * ∑ p, error U V H p := by
  have ht := sum_congr (s₁ := univ) rfl (fun p _ => split_loss U V P H h p)
  have he := sum_le_sum (s := univ) (fun p _ => compare_source U V H p)
  simp only [sum_add_distrib,←sum_div,sum_output _ _ (by decide : 2 ≠ 0),
    sum_sample _ _ (by decide : 2 ≠ 0)] at ht
  simp only [sum_add_distrib,←mul_sum] at he
  rw [←mul_sum (a := (2:ℝ))] at ht
  have hl := sum_nonneg (s := univ) (fun p _ => loss_nonneg U V P H p)
  linarith only [ht,he,hl,variation_bound U V P H]

private theorem cubic_single (x z : ℍ) {δ : ℝ} (hx : ‖x‖ ≤ δ) :
    ‖x‖^3 ≤ ‖z‖^3 / 32 + 25 * δ * ‖x - (1/4:ℝ) • z‖^2 := by
  have ht := norm_sub_norm_le x ((1/4:ℝ) • z)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at ht
  have hd := (norm_nonneg _).trans hx
  by_cases h : ‖x‖ ≤ (5/16:ℝ) * ‖z‖
  · have hh := pow_le_pow_left₀ (norm_nonneg _) h 3
    rw [mul_pow] at hh
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    linarith only [hh,pow_nonneg (norm_nonneg z) 3]
  · have hb : ‖x‖ ≤ 5 * ‖x - (1/4:ℝ) • z‖ := by linarith only [ht,not_le.mp h]
    have hs := mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) hd
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    linarith only [hs]

/-- A cubic input costs half a cubic output plus a multiple of the
already retained quadratic loss. Only the input chords need be small. -/
theorem cubic_balance {δ : ℝ} (hd : 0 ≤ δ)
    (hu : ∀ q ∈ P, ‖plaquetteChord U q‖ ≤ δ) :
    moment U P 3 ≤ moment V H 3 / 2 + 25 * δ / 4 * ∑ p, loss U V P H p := by
  have h (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) :
      ‖sample U P p b j‖ ≤ δ := by
    rw [sample_norm]
    split
    · exact hu _ (by assumption)
    · exact hd
  have hh := sum_le_sum (s := univ) (fun p _ => sum_le_sum (s := univ) (fun b _ =>
    sum_le_sum (s := univ) (fun j _ =>
      cubic_single _ (output V H p) (h p b j))))
  rw [sum_sample _ _ (by decide : 3 ≠ 0)] at hh
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  norm_num only [PathIndex,Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,←sum_div,←mul_sum] at hh
  rw [sum_output _ _ (by decide : 3 ≠ 0)] at hh
  unfold loss
  linarith only [hh]

/-- Fine plaquettes read by all rectangles and their ordered connectors. -/
def patch (H : Finset (Plaquette 4 n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.filter (fun q => 0 < polarCubicPull (mask H) q)

theorem patch_local (q : Plaquette 4 (doubleIndex n)) (hq : q ∈ patch H) :
    ∃ p ∈ H, dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) ≤ 6 := by
  obtain ⟨p,hp,hd⟩ := polarCubicPull_locality (mask_nonneg H) q (mem_filter.mp hq).2
  exact ⟨p,by by_contra hn; simp [mask,hn] at hp,hd⟩

theorem covers_patch : Covers (patch H) H := by
  intro p hp b j
  let q := source p b j
  have h (x : Plaquette 4 n) (c : PathIndex) (i : Fin 4) :
      0 ≤ if source x c i = q then mask H x else 0 := by
    split
    · exact mask_nonneg _ _
    · exact le_rfl
  have hr : 0 < rectanglePull (mask H) q := by
    unfold rectanglePull
    refine mul_pos (by norm_num) (sum_pos' (fun y _ => sum_nonneg fun c _ =>
      sum_nonneg fun i _ => h y c i) ⟨p,mem_univ _, ?_⟩)
    refine sum_pos' (fun c _ => sum_nonneg fun i _ => h p c i) ⟨b,mem_univ _, ?_⟩
    refine sum_pos' (fun i _ => h p b i) ⟨j,mem_univ _, ?_⟩
    simp [q,source,mask,hp]
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hr)
    (mul_nonneg (by norm_num)
      (neighborhoodPull_nonneg (pathLinkPull_nonneg (linkShare_nonneg (mask_nonneg H))) q))

private lemma potential_cubic_le (q : Plaquette 4 n) :
    potentialCubic (SU2WilsonBlockIntegration.potential (holonomy (fun j => V (linkAt q j)))) ≤
      ‖plaquetteChord V q‖^3 := by
  let x := holonomy (fun j => V (linkAt q j))
  have hs : SU2WilsonBlockIntegration.potential x ≤ ‖plaquetteChord V q‖^2 := by
    rw [plaquetteChord,norm_quaternion_sub_one_sq]
    exact le_mul_of_one_le_left (potential_bounds _).1 (by norm_num)
  have he := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hs⟩
  exact (mul_le_mul hs he (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq (pow_succ _ 2).symm

/-- Sum of the soft costs with the exact plaquette multiplicity on H. -/
def patchNoise : ℝ := ∑ p ∈ H, noise U V p

theorem patchNoise_le : patchNoise U V H ≤ 6 * softPenalty V U := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun p _ _ => noise_nonneg U V p)).trans_eq ?_
  exact sum_linkAt_total (softGap V U)

private lemma sum_error (hp : patch H ⊆ P) :
    ∑ p, error U V H p ≤ moment V H 3 + 2^40 * moment U P 3 + patchNoise U V H := by
  let f (q : Plaquette 4 (doubleIndex n)) :=
    potentialCubic (SU2WilsonBlockIntegration.potential (holonomy (fun j => U (linkAt q j))))
  have hf (q : Plaquette 4 (doubleIndex n)) : 0 ≤ f q :=
    potentialCubic_nonneg (potential_bounds _).1
  have hl (q : Plaquette 4 (doubleIndex n)) : polarCubicPull (mask H) q * f q ≤
      2^40 * (if q ∈ P then ‖plaquetteChord U q‖^3 else 0) := by
    by_cases h : q ∈ P
    · simp only [h,ite_true]
      exact mul_le_mul ((polarCubicPull_le (mask_nonneg H)
        (fun p => by simp [mask]; split <;> norm_num) q).trans (by norm_num))
        (potential_cubic_le U q) (hf _) (by norm_num)
    · have hq : polarCubicPull (mask H) q ≤ 0 := le_of_not_gt fun hq =>
        h (hp (mem_filter.mpr ⟨mem_univ _,hq⟩))
      simp only [h,ite_false,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hq (hf _)
  have hc : ∑ q, polarCubicPull (mask H) q * f q ≤ 2^40 * moment U P 3 := by
    simpa [←mul_sum,moment] using sum_le_sum (s := univ) (fun q _ => hl q)
  have hd := weighted_defectBudget_cubic_le U (mask_nonneg H)
  have hs := weighted_sourceBudget_cubic_le U (mask_nonneg H)
  have hd₀ := sum_nonneg (s := univ) (fun p _ => mul_nonneg (mask_nonneg H p)
    (potentialCubic_nonneg (defectBudget_nonneg U p)))
  have hs₀ := sum_nonneg (s := univ) (fun p _ => mul_nonneg (mask_nonneg H p)
    (potentialCubic_nonneg (sourceBudget_nonneg U p)))
  simp only [polarCubicPull,add_mul,mul_assoc,sum_add_distrib,←mul_sum,f] at hc
  have he : ∑ p, mask H p * noise U V p = patchNoise U V H := by
    simp [mask,ite_mul,patchNoise]
  simp only [error,mul_add,sum_add_distrib,he,sum_output _ _ (by decide : 3 ≠ 0)]
  linarith only [hc,hd,hs,hd₀,hs₀]

/-- Local comparison energy, in squared quaternion chord units. -/
def reserve := moment V H 2 - 2^64 * moment V H 3

theorem reserve_le : reserve V H ≤ moment V H 2 :=
  sub_le_self _ (mul_nonneg (by norm_num) (moment_nonneg V H 3))

theorem reserve_lower (hu : ∀ p ∈ H, ‖plaquetteChord V p‖ ≤ 1/2^65) :
    moment V H 2 / 2 ≤ reserve V H := by
  have h := sum_le_sum (s := H) (fun p hp =>
    mul_le_mul_of_nonneg_left (hu p hp) (sq_nonneg ‖plaquetteChord V p‖))
  simp only [←pow_succ,←sum_mul] at h
  unfold reserve moment
  linarith only [h]

/-- Leading coefficient one on any selected set of output plaquettes.
The input smallness test concerns only a fixed enlargement of that set.
No hypothesis is imposed on the output or the soft discrepancies. -/
theorem local_balance (hp : patch H ⊆ P) (hu : ∀ q ∈ P, ‖plaquetteChord U q‖ ≤ 1/2^72) :
    reserve V H + 2^62 * moment V H 3 + (∑ p, loss U V P H p) / 16 ≤
      reserve U P + 1049108 * patchNoise U V H := by
  have h : Covers P H := fun p h b j => hp (covers_patch H p h b j)
  have ha := quadratic_balance U V P H h
  have hb := cubic_balance U V P H (by norm_num) hu
  have hc := sum_error U V P H hp
  have hl := sum_nonneg (s := univ) (fun p _ => loss_nonneg U V P H p)
  unfold reserve
  linarith only [ha,hb,hc,hl,moment_nonneg V H 3]

/-- A fixed radius in fine units, with the torus metric. -/
def Neighborhood : Prop := ∀ p ∈ H, ∀ q : Plaquette 4 (doubleIndex n),
  dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) ≤ 6 → q ∈ P

lemma Neighborhood.covers (hp : Neighborhood P H) : patch H ⊆ P := by
  intro q hq
  obtain ⟨p,h,hd⟩ := patch_local H q hq
  exact hp p h q hd

/-- All input chords on P are small, with no bound on their sum. -/
def Regular := ∀ q ∈ H, ‖plaquetteChord V q‖ ≤ 1/2^72

private lemma regular_potential (hu : Regular V H) (p : Plaquette 4 n) (hp : p ∈ H) :
    SU2WilsonBlockIntegration.potential (holonomy (fun j => V (linkAt p j))) ≤ 1/2^144 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (hu p hp) 2
  rw [plaquetteChord,norm_quaternion_sub_one_sq] at he
  linarith only [he]

private lemma regular_defect (hp : Neighborhood P H) (hu : Regular U P)
    (p : Plaquette 4 n) (h : p ∈ H) : defectBudget U p ≤ 8192 * (1/2^144) := by
  have hr (i : Fin 4) (b : PathIndex) (j : Fin 2) :
      relativeLink U (pathStraightLink (linkAt p i) b j) ≤ 512 * (1/2^144) := by
    let l := pathStraightLink (linkAt p i) b j
    have hc (q) (hq : q ∈ linkNeighborhood l) : q ∈ P := by
      refine hp p h q ((dist_triangle _ l _).trans ?_)
      rw [dist_comm _ l]
      linarith only [linkNeighborhood_radius l q hq, pathStraightLink_near_plaquette p i b j]
    have hs := sum_le_sum (s := linkNeighborhood l) (fun q hq =>
      regular_potential U P hu q (hc q hq))
    rw [sum_const,nsmul_eq_mul] at hs
    have ha : ((linkNeighborhood l).card : ℝ) ≤ 8 := by exact_mod_cast card_linkNeighborhood_le l
    exact (relativeLink_neighborhood_le U l).trans (by linarith only [hs,ha])
  have hd (i : Fin 4) : meanDefect U (linkAt p i) ≤ 2048 * (1/2^144) := by
    have ht (b : PathIndex) : SU2WilsonBlockIntegration.potential
        (path U (linkAt p i) b * (blockField U (linkAt p i))⁻¹) ≤ 2048 * (1/2^144) := by
      have h₀ := hr i b 0
      have h₁ := hr i b 1
      norm_num [pathStraightLink] at h₀ h₁
      linarith only [h₀,h₁,path_potential_le U (linkAt p i) b]
    have he := sum_le_sum (s := univ) (fun b _ => ht b)
    rw [meanDefect_eq]
    norm_num only [sum_const,card_univ,nsmul_eq_mul,PathIndex,Cell,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_ofNat,Nat.cast_pow] at he
    linarith only [he]
  refine (sum_le_sum (s := univ) (fun i _ => hd i)).trans ?_
  norm_num

private lemma regular_source (hp : Neighborhood P H) (hu : Regular U P)
    (p : Plaquette 4 n) (h : p ∈ H) :
    sourceBudget U p ≤ 4 * (1/2^144) ∧ ‖sourceLinear U p‖ ≤ 4 * (1/2^72) := by
  have hs (b : PathIndex) (i : Fin 4) : source p b i ∈ P :=
    Neighborhood.covers P H hp (covers_patch H p h b i)
  constructor
  · have he := sum_le_sum (s := univ) (fun b _ => sum_le_sum (s := univ) (fun i _ =>
      regular_potential U P hu _ (hs b i)))
    norm_num only [sum_const,card_univ,nsmul_eq_mul,PathIndex,Cell,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_ofNat,Nat.cast_pow] at he
    unfold sourceBudget
    unfold source at he
    linarith only [he]
  · have he (b : PathIndex) (i : Fin 4) :
        ‖quaternion (transportedFace U p b i) - 1‖ ≤ 1/2^72 := by
      have ha := sample_norm U P p b i
      simp only [sample,hs b i,ite_true] at ha
      exact ha.trans_le (hu _ (hs b i))
    refine (average_norm_le _).trans ?_
    have hl := sum_le_sum (s := univ) (fun b _ =>
      (norm_sum_le univ (fun i => quaternion (transportedFace U p b i)-1)).trans
        (sum_le_sum fun i _ => he b i))
    norm_num only [sum_const,card_univ,nsmul_eq_mul,PathIndex,Cell,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_ofNat,Nat.cast_pow] at hl
    linarith only [hl]

set_option maxRecDepth 2048 in
theorem large_output (hp : Neighborhood P H) (hu : Regular U P)
    (p : Plaquette 4 n) (h : p ∈ H) (hv : 1/2^65 < ‖plaquetteChord V p‖) :
    ‖plaquetteChord V p‖^2 ≤ 64 * noise U V p := by
  have hc := norm_plaquetteChord_le V U p
  obtain ⟨h₁,h₂⟩ := regular_source U P H hp hu p h
  have hr := regular_defect U P H hp hu p h
  have he : ‖plaquetteChord V p‖ ≤ 4 * softRootBudget V U p := by
    linarith only [hc,h₁,h₂,hr,hv]
  have hb := sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i : Fin 4 => Real.sqrt (softGap V U (linkAt p i)))
  simp only [Real.sq_sqrt (softGap_nonneg V U _),card_univ,Fintype.card_fin,Nat.cast_ofNat] at hb
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  unfold noise softRootBudget
  linarith only [hb]

/-- A nonnegative version of the comparison energy. On small fields it
coincides with the cubic subtraction. -/
def energy := ∑ p ∈ H, max (‖plaquetteChord V p‖^2 / 2)
  (‖plaquetteChord V p‖^2 - 2^64 * ‖plaquetteChord V p‖^3)

lemma energy_eq (h : ∀ p ∈ H, ‖plaquetteChord V p‖ ≤ 1/2^65) :
    energy V H = reserve V H := by
  unfold energy reserve moment
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => max_eq_right ?_
  linarith only [mul_le_mul_of_nonneg_left (h p hp) (sq_nonneg ‖plaquetteChord V p‖)]

theorem energy_sandwich :
    moment V H 2 / 2 ≤ energy V H ∧ energy V H ≤ moment V H 2 := by
  unfold energy moment
  rw [sum_div]
  refine ⟨sum_le_sum (fun p _ => le_max_left _ _), sum_le_sum (fun p _ => max_le ?_ ?_)⟩
  · linarith only [sq_nonneg ‖plaquetteChord V p‖]
  · exact sub_le_self _ (by positivity)

set_option maxRecDepth 2048 in
/-- The corrected energy on an arbitrary region, for the actual nonlinear
block and any retained field. The geometric buffer and all constants are
independent of volume. -/
theorem descent (hp : Neighborhood P H) (hu : Regular U P) :
    energy V H ≤ energy U P + 1049108 * patchNoise U V H := by
  let L := H.filter (fun p => ‖plaquetteChord V p‖ ≤ 1/2^65)
  let R := H \ L
  have hL : L ⊆ H := filter_subset _ _
  have hR : R ⊆ H := sdiff_subset
  have hsmall : Neighborhood P L := fun p h => hp p (hL h)
  have he : energy V L ≤ energy U P + 1049108 * patchNoise U V L := by
    rw [energy_eq V L (fun _ h => (mem_filter.mp h).2),
      energy_eq U P (fun q h => (hu q h).trans (by norm_num))]
    have hl := sum_nonneg (s := univ) (fun p _ => loss_nonneg U V P L p)
    linarith only [local_balance U V P L (Neighborhood.covers P L hsmall) hu,hl,
      moment_nonneg V L 3]
  have hr : energy V R ≤ 1049108 * patchNoise U V R := by
    refine (energy_sandwich V R).2.trans ?_
    unfold moment patchNoise
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have ht : 1/2^65 < ‖plaquetteChord V p‖ :=
      lt_of_not_ge (fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hR h,hh⟩))
    exact (large_output U V P H hp hu p (hR h) ht).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (noise_nonneg U V p))
  have hs : energy V R + energy V L = energy V H := sum_sdiff hL
  have hn : patchNoise U V R + patchNoise U V L = patchNoise U V H := sum_sdiff hL
  linarith only [he,hr,hs,hn]

/-- Keep the energy outside a union of radius-seven balls. Distances are
between base points in the sup metric on the periodic lattice. -/
def outside (S : Finset (Link 4 n)) : Finset (Plaquette 4 n) :=
  H.filter fun p => ∀ e ∈ S, 7 < dist (linkAt p 0) e

def charge (c : ℝ) (S : Finset (Link 4 n)) : ℝ :=
  energy V (outside H S) + c * S.card

/-- Each exceptional ball costs c, irrespective of how many large
plaquettes it contains. The centers are chosen jointly on each region. -/
def budget (c : ℝ) : ℝ := univ.inf' univ_nonempty (charge V H c)

variable {c : ℝ}

lemma budget_le (S : Finset (Link 4 n)) : budget V H c ≤ charge V H c S :=
  inf'_le _ (mem_univ _)

lemma attained : ∃ S, budget V H c = charge V H c S := by
  obtain ⟨S,_,he⟩ := exists_mem_eq_inf' univ_nonempty (charge V H c)
  exact ⟨S,he⟩

lemma budget_le_energy : budget V H c ≤ energy V H := by
  simpa [charge,outside] using budget_le V H (c := c) ∅

lemma energy_mono {I : Finset (Plaquette 4 n)} (h : I ⊆ H) :
    energy V I ≤ energy V H :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ =>
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left _ _))

set_option maxRecDepth 2048 in
theorem regular_outside (hc : 0 ≤ c) (hu : c ≤ 1/2^145)
    {S : Finset (Link 4 n)} (h : budget V H c = charge V H c S) :
    Regular V (outside H S) := by
  intro p hp
  let T := insert (linkAt p 0) S
  have hs : outside H T ⊆ (outside H S).erase p := by
    intro q hq
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hm,fun e he => hd e (mem_insert_of_mem he)⟩⟩
    rintro rfl
    have := hd _ (mem_insert_self _ _)
    norm_num at this
  have hcard : (T.card : ℝ) ≤ S.card + (1:ℝ) := by
    exact_mod_cast card_insert_le (linkAt p 0) S
  have hb := budget_le V H (c := c) T
  rw [h] at hb
  unfold charge at hb
  have he : energy V (outside H T) + ‖plaquetteChord V p‖^2 / 2 ≤
      energy V (outside H S) := by
    refine (add_le_add (energy_mono V _ hs) (le_max_left _ (‖plaquetteChord V p‖^2 - 2^64 * ‖plaquetteChord V p‖^3))).trans ?_
    unfold energy
    exact (sum_erase_add _ _ hp).le
  by_contra! hgt
  have ht := pow_lt_pow_left₀ hgt (by norm_num : (0:ℝ) ≤ 1/2^72) (by decide : (2:ℕ) ≠ 0)
  linarith only [he,ht,hb,hu,mul_le_mul_of_nonneg_left hcard hc]


lemma dist_lift_halfLink (e : Link 4 (doubleIndex n)) :
    dist e (blockEdge (halfLink e) 0) ≤ 1 := by
  rw [dist_link_eq,blockEdge_zero]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  let z := e.1 i
  let y := doubleCoordinate n (halfCoordinate n z)
  have he : z.val = y.val + z.val % 2 := by
    simp only [y,val_doubleCoordinate,val_halfCoordinate]
    omega
  have hh : z = y + ((z.val % 2 : ℕ) : ZMod (doubleIndex n+3)) := by
    simpa using congrArg (fun m : ℕ => (m : ZMod (doubleIndex n+3))) he
  apply dist_coordinateCircle_le_one (x := y) _ (Or.inl rfl)
  rcases (show z.val % 2 = 0 ∨ z.val % 2 = 1 by omega) with hz|hz
  · left; simpa only [hz,Nat.cast_zero,add_zero] using hh
  · right; simpa only [hz,Nat.cast_one] using hh

/-- The factor two pays for the six-step buffer, the seven-step
exceptional region and the unit displacement of its center. -/
theorem Neighborhood.outside (hp : Neighborhood P H) (S : Finset (Link 4 (doubleIndex n))) :
    Neighborhood (outside P S) (outside H (S.image halfLink)) := by
  intro p h q hd
  obtain ⟨hm,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hp p hm q hd, fun l hl => ?_⟩
  let a := blockEdge (linkAt p 0) 0
  have ha : dist (linkAt q 0) a ≤ 6 := by
    rw [show a = blockEdge (linkAt p 0) 0 from rfl,blockEdge_zero,dist_link_eq]
    rw [dist_link_eq] at hd
    exact hd
  have ht := dist_triangle a (linkAt q 0) (blockEdge (halfLink l) 0)
  rw [dist_comm a (linkAt q 0),show a = blockEdge (linkAt p 0) 0 from rfl,dist_blockEdge_zero] at ht
  linarith only [ht,ha,dist_triangle (linkAt q 0) l (blockEdge (halfLink l) 0),
    he _ (mem_image_of_mem halfLink hl),dist_lift_halfLink l]

/-- One step, including arbitrarily large fine and coarse fields.
Neither the energy coefficient nor the cost per exceptional ball grows. -/
theorem budget_descent (hc : 0 ≤ c) (hu : c ≤ 1/2^145) (hp : Neighborhood P H) :
    budget V H c ≤ budget U P c + 1049108 * patchNoise U V H := by
  obtain ⟨S,h⟩ := attained U P (c := c)
  have he := descent U V _ _ (Neighborhood.outside P H hp S) (regular_outside U P hc hu h)
  have hn : patchNoise U V (outside H (S.image halfLink)) ≤ patchNoise U V H :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => noise_nonneg U V p)
  have hcard : ((S.image halfLink).card:ℝ) ≤ S.card := by exact_mod_cast card_image_le
  refine (budget_le V H (S.image halfLink)).trans ?_
  rw [h]
  unfold charge
  linarith only [he,hn,mul_le_mul_of_nonneg_left hcard hc]


def ball (e : Link 4 n) := H.filter (fun p => dist (linkAt p 0) e ≤ 7)

/-- Test the minimum by a nonnegative packing. No volume factor is
lost on sparse sets, and a dense region pays only once per ball. -/
theorem packing (w : Plaquette 4 n → ℝ) (hw : ∀ p, 0 ≤ w p)
    (he : ∀ p ∈ H, w p ≤ ‖plaquetteChord V p‖^2 / 2)
    (hb : ∀ e, ∑ p ∈ ball H e, w p ≤ c) :
    ∑ p ∈ H, w p ≤ budget V H c := by
  obtain ⟨S,h⟩ := attained V H (c := c)
  rw [h,charge,←sum_sdiff (filter_subset (fun p => ∀ e ∈ S, 7 < dist (linkAt p 0) e) H)]
  rw [add_comm]
  refine add_le_add (le_trans ?_ (energy_sandwich V (outside H S)).1) ?_
  · unfold moment
    rw [sum_div]
    exact sum_le_sum fun p h => he p (mem_filter.mp h).1
  · have hs : H \ outside H S ⊆ S.biUnion (ball H) := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      simp only [outside,mem_filter,h₁,true_and,not_forall,not_lt] at h₂
      obtain ⟨l,hl,hd⟩ := h₂
      exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨h₁,hd⟩⟩
    calc
      _ ≤ ∑ p ∈ S.biUnion (ball H), w p :=
          sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hw p)
      _ ≤ ∑ e ∈ S, ∑ p ∈ ball H e, w p :=
          Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_biUnion_le_of_nonneg S (ball H) w hw
      _ ≤ ∑ _ ∈ S, c := sum_le_sum fun e _ => hb e
      _ = c * S.card := by simp [mul_comm]


private lemma count_range {A B : Type} [Fintype A] (T : Finset B) (f : A → B)
    (h : ∀ b ∈ T, ∃ a, f a = b) : T.card ≤ Fintype.card A := by
  have he : T ⊆ univ.image f := fun b hb => by
    obtain ⟨a,ha⟩ := h b hb
    exact mem_image.mpr ⟨a,mem_univ _,ha⟩
  exact (card_le_card he).trans (card_image_le.trans_eq card_univ)

theorem ball_card (e : Link 4 n) : (ball H e).card ≤ 15^4 * 6 := by
  let f : (Fin 4 → Fin 15) × Plane 4 → Plaquette 4 n :=
    fun z => ((fun i => e.1 i + ((z.1 i).val : ZMod (n+3)) - 7), z.2)
  have he : ∀ p ∈ ball H e, ∃ a, f a = p := by
    intro p hp
    have hd := (mem_filter.mp hp).2
    rw [dist_link_eq] at hd
    let d (i : Fin 4) := (p.1 i - e.1 i).valMinAbs
    have hu (i : Fin 4) : (d i).natAbs ≤ 7 := by
      have hh := (dist_le_pi_dist (position (linkAt p 0)) (position e) i).trans hd
      change dist (coordinateCircle n (p.1 i)) (coordinateCircle n (e.1 i)) ≤ 7 at hh
      rw [dist_eq_norm,← map_sub,norm_coordinateCircle_eq] at hh
      exact_mod_cast hh
    let a (i : Fin 4) : Fin 15 := ⟨(d i + 7).toNat, by have := hu i; omega⟩
    refine ⟨(a,p.2),Prod.ext ?_ rfl⟩
    funext i
    change e.1 i + ((d i + 7).toNat : ZMod (n+3)) - 7 = p.1 i
    have hh : ((d i + 7).toNat : ℤ) = d i + 7 := Int.toNat_of_nonneg (by have := hu i; omega)
    have hh' := congrArg (fun z : ℤ => (z : ZMod (n+3))) hh
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_ofNat,d,ZMod.coe_valMinAbs] at hh'
    rw [hh']
    abel
  refine (count_range _ f he).trans ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    show Fintype.card (Plane 4) = 6 by decide]

/-- Comparison with actual Wilson action is made just at the two
ends of a history. The packing inequality also permits localized tests. -/
theorem budget_sandwich :
    moment V H 2 / 2^166 ≤ budget V H (1/2^145) ∧ budget V H (1/2^145) ≤ moment V H 2 := by
  refine ⟨?_,(budget_le_energy V H).trans (energy_sandwich V H).2⟩
  unfold moment
  rw [sum_div]
  refine packing V H _ (fun p => by positivity) (fun p _ => ?_) (fun e => ?_)
  · linarith only [sq_nonneg ‖plaquetteChord V p‖]
  calc
    _ ≤ ∑ _p ∈ ball H e, (4:ℝ) / 2^166 := by
      refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [plaquetteChord,norm_quaternion_sub_one_sq]
      linarith only [(SU2WilsonBlockIntegration.potential_bounds
        (holonomy (fun i => V (linkAt p i)))).2]
    _ ≤ 1 / 2^145 := by
      rw [sum_const,nsmul_eq_mul]
      have h : ((ball H e).card : ℝ) ≤ 15^4 * 6 := by exact_mod_cast ball_card H e
      linarith only [h]


theorem separated_lower (hc : 0 ≤ c)
    (hs : ∀ p ∈ H, ∀ q ∈ H, dist (linkAt p 0) (linkAt q 0) ≤ 14 → p = q) :
    ∑ p ∈ H, min (‖plaquetteChord V p‖^2 / 2) c ≤ budget V H c := by
  refine packing V H _ (fun p => le_min (by positivity) hc) (fun _ _ => min_le_left _ _) ?_
  intro e
  by_cases hb : (ball H e).Nonempty
  · obtain ⟨p,hp⟩ := hb
    have hu : ball H e = {p} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hp,?_⟩
      intro q hq
      have hh := (mem_filter.mp hq).2
      have hi := (mem_filter.mp hp).2
      rw [dist_comm] at hi
      exact hs q (mem_filter.mp hq).1 p (mem_filter.mp hp).1
        ((dist_triangle _ e _).trans (by linarith only [hi,hh]))
    rw [hu,sum_singleton]
    exact min_le_right _ _
  · rw [not_nonempty_iff_eq_empty.mp hb,sum_empty]
    exact hc

open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply plaquetteAction_gauge totalAction)
open SU2WilsonAveragedLaplace (History finestField historyPenalty historyAction historyCost)

lemma budget_gauge (g : Site 4 n → SU2) :
    budget (WilsonDyadicGeometry.gaugeAct g V) H c = budget V H c := by
  have he (p : Plaquette 4 n) :
      ‖plaquetteChord (WilsonDyadicGeometry.gaugeAct g V) p‖ = ‖plaquetteChord V p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [plaquetteChord,plaquetteChord,norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,
      ← plaquetteAction_apply,← plaquetteAction_apply,plaquetteAction_gauge]
  simp only [budget,charge,energy,he]

/-- Pull a set back by one full dependence neighborhood. -/
def parents := univ.filter (fun q : Plaquette 4 (doubleIndex n) => ∃ p ∈ H,
  dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) ≤ 6)

lemma parents_neighborhood : Neighborhood (parents H) H :=
  fun p hp _ hq => mem_filter.mpr ⟨mem_univ _,p,hp,hq⟩

def cone : (j : ℕ) → Finset (Plaquette 4 (scaleIndex n j))
  | 0 => H
  | j+1 => parents (cone j)

theorem cone_local (j : ℕ) (p : Plaquette 4 (scaleIndex n j)) (hp : p ∈ cone H j) :
    ∃ q ∈ H, dist (linkAt p 0) (scaleAnchor j (linkAt q 0)) ≤ 6 * (2^j - 1) := by
  induction j with
  | zero => exact ⟨p,hp,by simp [scaleAnchor]⟩
  | succ j ih =>
    obtain ⟨r,hr,hd⟩ := (mem_filter.mp hp).2
    obtain ⟨q,hq,h⟩ := ih r hr
    refine ⟨q,hq,?_⟩
    have he : dist (linkAt p 0) (blockEdge (linkAt r 0) 0) ≤ 6 := by
      rw [blockEdge_zero,dist_link_eq]
      rw [dist_link_eq] at hd
      exact hd
    rw [scaleAnchor]
    refine (dist_triangle _ (blockEdge (linkAt r 0) 0) _).trans ?_
    rw [dist_blockEdge_zero,pow_succ]
    linarith only [he,h]


/-- The actual soft costs, localized at each depth. An interior
edge occurs at most six times. -/
def coneNoise : (j : ℕ) → SU2WilsonAveragedBlock.Field n → History n j → ℝ
  | 0, V, y => patchNoise y V H
  | j+1, V, y => coneNoise j V y.2 +
      patchNoise y.1 (finestField n j y.2) (cone H (j+1))

theorem coneNoise_le (j : ℕ) (y : History n j) :
    coneNoise H j V y ≤ 6 * historyPenalty n j (V,y) := by
  induction j with
  | zero => exact patchNoise_le y V H
  | succ j ih =>
    rw [coneNoise,SU2WilsonAveragedLaplace.historyPenalty,ContinuousMap.coe_mk,mul_add,add_comm]
    exact add_le_add (patchNoise_le _ _ _) (ih y.2)

/-- Local comparison for j+1 successive dyadic steps. The only
external cost is the actual kernel misalignment on the cone. -/
theorem budget_history (hc : 0 ≤ c) (hu : c ≤ 1/2^145) (j : ℕ) (y : History n j) :
    budget V H c ≤ budget (finestField n j y) (cone H (j+1)) c +
      1049108 * coneNoise H j V y := by
  induction j with
  | zero => exact budget_descent y V _ H hc hu (parents_neighborhood H)
  | succ j ih =>
    have he := budget_descent y.1 (finestField n j y.2) _ _ hc hu
      (parents_neighborhood (cone H (j+1)))
    rw [finestField,cone,coneNoise]
    linarith only [ih y.2,he]

theorem local_history (j : ℕ) (y : History n j) :
    moment V H 2 / 2^166 ≤ moment (finestField n j y) (cone H (j+1)) 2 +
      1049108 * coneNoise H j V y :=
  (budget_sandwich V H).1.trans ((budget_history V H (by norm_num) le_rfl j y).trans
    (add_le_add_left (budget_sandwich _ _).2 _))


lemma budget_le_action : budget V H c ≤ 2 * totalAction n V := by
  refine (budget_le_energy V H).trans ((energy_sandwich V H).2.trans ?_)
  rw [moment_sq,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun p _ _ => (SU2WilsonBlockIntegration.potential_bounds _).1)) (by norm_num)


/-- The soft cost is counted at most six times. The calibration 4
therefore allows one fixed fraction of the full localized budget. -/
theorem budget_history_four (hc : 0 ≤ c) (hu : c ≤ 1/2^145) (j : ℕ) (y : History n j) :
    budget V H c / 1573662 ≤ historyAction n j 4 (V,y) := by
  have he := budget_history V H hc hu j y
  have hh := budget_le_action (finestField n j y) (cone H (j+1)) (c := c)
  have hn := coneNoise_le V H j y
  have ht := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (finestField n j y)
  rw [historyAction,ContinuousMap.coe_mk]
  linarith only [he,hh,hn,ht]

theorem historyCost_four {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) (y : History n j) :
    β * totalAction n V / 2^186 ≤ historyCost n j β 4 (V,y) := by
  refine le_trans ?_ (SU2WilsonAveragedLaplace.historyCost_bounds n hβ (by norm_num : (0:ℝ) ≤ 4) j V y).1
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hβ
  have he := (budget_sandwich V univ).1
  rw [moment_sq,← SU2WilsonAssembly.ScaleTwo.totalAction_apply] at he
  linarith only [he,budget_history_four V univ (by norm_num) le_rfl j y,
    SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ V]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve
