import Mettapedia.QuantumTheory.YangMills.CenteredTileHistory
import Mettapedia.QuantumTheory.YangMills.SU2PlaquetteMoment
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget

/-!
# Normalizing factors along centered histories

Separate the finite-precision path variance from the cost of the
actual draws. The quadratic projection error is uniform in the
precision on regular links. The global estimate also permits
arbitrary numbers of links with small or vanishing means.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion BigOperators

namespace Mettapedia.QuantumTheory.YangMills

namespace WilsonFiniteKernelExtraction

open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonCouplingOrder SU2WilsonAveragedClassical

variable {s r : ℝ}

theorem radial_tangent (hr : r ≤ 1) :
    coefficient s * (1-r) ≤ radialRemainder s r := by
  rcases hr.eq_or_lt with rfl | h
  · simp [radialRemainder]
  have ht := (WilsonKernelGlobalBudget.radialRemainder_convex s).slope_le_deriv
    (Set.mem_univ r) (Set.mem_univ 1) h (hasDerivAt_radialRemainder s 1).differentiableAt
  rw [(hasDerivAt_radialRemainder s 1).deriv,slope_def_field,
    show radialRemainder s 1 = 0 by simp [radialRemainder]] at ht
  unfold coefficient
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp ht]

theorem radial_logarithm (hs : 0 ≤ s) (hr : 0 < r) (hu : r ≤ 1) :
    radialRemainder s r ≤ -(coefficient s) * Real.log r := by
  let f (z : ℝ) := radialRemainder s z + coefficient s * Real.log z
  have hd (z : ℝ) (hz : 0 < z) :=
    (hasDerivAt_radialRemainder s z).add ((Real.hasDerivAt_log hz.ne').const_mul (coefficient s))
  have hm : MonotoneOn f (Set.Icc r 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hd z (hr.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (hr.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hp : 0 < z := hr.trans_le (interior_subset hz).1
    rw [(hd z hp).deriv]
    have he := coefficient_mono (Set.mem_Ici.mpr (mul_nonneg hs hp.le)) (Set.mem_Ici.mpr hs)
      (mul_le_of_le_one_right hs (interior_subset hz).2)
    rw [coefficient, ← radialMean_scale] at he
    apply nonneg_of_mul_nonneg_left _ hp
    rw [add_mul,mul_assoc (coefficient _),inv_mul_cancel₀ hp.ne']
    linarith only [he]
  have hh := hm ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
  simp only [f,Real.log_one,mul_zero,add_zero,show radialRemainder s 1 = 0 by simp [radialRemainder]] at hh
  linarith only [hh]

theorem entropy_sharp (hs : 0 ≤ s) (hr : 1/2 ≤ r) (hu : r ≤ 1) :
    entropy s r ≤ 3 * (1-r)^2 := by
  have hp : 0 < r := by linarith
  let f (z : ℝ) := -Real.log z - (1-z) - (1-z)^2
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt f (-z⁻¹ + 1 + 2 * (1-z)) z := by
    have hg := (hasDerivAt_id' z).const_sub 1
    convert! (((Real.hasDerivAt_log hz.ne').neg.sub hg).sub (hg.pow 2)) using 1
    norm_num
  have hm : MonotoneOn f (Set.Icc r 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hd z (hp.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (hp.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
    intro z hz
    have h := interior_subset hz
    have hz' := hp.trans_le h.1
    rw [(hd z hz').deriv]
    apply nonneg_of_mul_nonneg_left _ hz'
    rw [add_mul,add_mul,neg_mul,inv_mul_cancel₀ hz'.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hr.trans h.1)) (sub_nonneg.mpr h.2)]
  have hl : -(Real.log r) ≤ (1-r)+(1-r)^2 := by
    have hh := hm ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
    norm_num [f] at hh
    linarith
  unfold entropy
  linarith only [radial_logarithm hs hp hu,mul_le_mul_of_nonneg_left hl (coefficient_nonneg hs),
    mul_le_mul_of_nonneg_right (coefficient_le_three_halves hs) (sq_nonneg (1-r)),sq_nonneg (1-r)]

end WilsonFiniteKernelExtraction

namespace CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock Excess
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)
open SU2WilsonAveragedNormalizer (radialRemainder)
open SU2WilsonAveragedClassical (relativeKernelCost)
open SU2WilsonCouplingOrder (coefficient_le_three_halves)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable {k m : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]
variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n))

def lengthAt (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i : Axis) := ‖(rectangle k n).center U (x,i)‖

omit [∀ i, NeZero (n i)] in
theorem length_le (x : Box n) (i : Axis) : lengthAt k n U x i ≤ 1 := by
  have h := norm_mid (paths_available k) (pathAt k n U x i)
  rw [pathAt,mid_path] at h
  exact h

omit [∀ i, NeZero (n i)] in
theorem variance_le (x : Box n) (i : Axis) :
    1 - lengthAt k n U x i ^ 2 ≤ dispersion k n U x i := by
  have h := fluctuation (paths_available k) (pathAt k n U x i) (quaternion (transfer k n U x i))
  refine le_trans ?_ h.ge
  refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
  rw [pathAt,mid_path]
  exact le_rfl

def variancePrice (k : ℕ) := 4 * stripFactor k * overlap k

theorem variancePrice_nn (k : ℕ) : 0 ≤ variancePrice k := by
  have := strip_nn k
  unfold variancePrice overlap
  positivity

theorem variance_sum (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    ∑ x ∈ H, ∑ i, (1 - lengthAt k n U x i ^ 2) ≤ variancePrice k * faces U P 2 := by
  let u := fun i j (y : Box (dilate k n)) => if y ∈ P then front U y i j else 0
  have hn : ∀ i j y, 0 ≤ u i j y := by
    intro i j y
    unfold u
    split
    · exact front_nn _ _ _ _
    · exact le_rfl
  let d (x : Box n) := patch k u (anchor k n x) 2
  have hd (x) : 0 ≤ d x := patch_nn _ hn _ _
  have cost : ∑ x ∈ H, d x ^ 2 ≤ overlap k * faces U P 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)).trans ?_
    have hc := patch_cost k hn (show (0:ℝ)<2 by norm_num)
    simp only [Real.rpow_ofNat] at hc
    exact hc.trans_eq (by simp [u,ite_pow,faces,overlap])
  have hu (x) (hx : x ∈ H) : localBound (unit _) (anchor k n x) k U (d x) := by
    refine on_box _ _ _ fun y hy i j => ?_
    have hh := le_patch hn hy i j (show (0:ℝ)<2 by norm_num)
    rw [show u i j y = front U y i j from ite_eq_left (hin x hx hy)] at hh
    exact hh
  have hh (x) (hx : x ∈ H) (i : Axis) :
      1 - lengthAt k n U x i ^ 2 ≤ stripFactor k * d x ^ 2 :=
    (variance_le U x i).trans (spread_le U (hd _) (hu x hx)
      ⟨[],by simp,by simp [lengthVec]⟩ i)
  refine (sum_le_sum fun x hx => sum_le_sum fun i _ => hh x hx i).trans ?_
  have h := mul_le_mul_of_nonneg_left cost (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (strip_nn k))
  simpa [Axis,variancePrice,← mul_sum,mul_assoc] using h

def affected (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (H : Finset (Box n)) (ρ : ℝ) : ℕ :=
  ((H ×ˢ (univ : Finset Axis)).filter fun l => ‖(rectangle k n).center U l‖ < ρ).card

def correctionSum (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (H : Finset (Box n)) (s : ℝ) : ℝ :=
  ∑ l ∈ H ×ˢ (univ : Finset Axis), radialRemainder s ‖(rectangle k n).center U l‖

omit [∀ i, NeZero (n i)] in
theorem split_sum (s : ℝ) :
    (∑ l ∈ H ×ˢ (univ : Finset Axis), relativeKernelCost s ((rectangle k n).center U l) (V l)) =
    s/2 * (∑ l ∈ H ×ˢ (univ : Finset Axis),
      SU2WilsonForwardNoise.square ((rectangle k n).center U l) (V l)) +
      correctionSum k n U H s := by
  simp only [correctionSum,SU2WilsonAveragedNormalizer.relativeKernelCost_eq,
    SU2WilsonForwardNoise.square,sum_add_distrib,← mul_sum]
  ring

private theorem radial_split {r ρ s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hρ : 0 < ρ)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    radialRemainder s r ≤ 3/(2*ρ)*(1-r^2) +
      (if r < ρ then 2 + 3/2*Real.log (1+t) else 0) := by
  have hc : 0 ≤ 1-r^2 := by nlinarith
  split
  · have hh := WilsonKernelGlobalBudget.radialRemainder_le_chord (s := s) hr hu
    have hl := SU2RectangularTrace.kernelCorrection_log_bound hs
    have he := Real.log_le_log (by linarith : 0 < 1+s) (by linarith : 1+s ≤ 1+t)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    nlinarith only [hh,hl,he,
      mul_nonneg hr (SU2WilsonAveragedClassical.kernelCorrection_nonneg hs)]
  · rename_i h
    have hp := hρ.trans_le (le_of_not_gt h)
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have hl : -Real.log r ≤ (1-r^2)/ρ := by
      calc
        _ ≤ r⁻¹-1 := hh
        _ = (1-r)/r := by field_simp
        _ ≤ _ := div_le_div₀ hc (by nlinarith : 1-r ≤ 1-r^2) hρ (by linarith)
    rw [add_zero]
    refine (WilsonFiniteKernelExtraction.radial_logarithm hs hp hu).trans ?_
    rw [neg_mul, ← mul_neg]
    refine (mul_le_mul (coefficient_le_three_halves hs) hl
      (neg_nonneg.mpr (Real.log_nonpos hr hu)) (by norm_num)).trans_eq ?_
    ring

theorem correction_bound {ρ s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hρ : 0 < ρ)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    correctionSum k n U H s ≤ 3/(2*ρ)*variancePrice k * faces U P 2 +
      affected k n U H ρ * (2+3/2*Real.log (1+t)) := by
  have h (l : Box n × Axis) : ‖(rectangle k n).center U l‖ ≤ 1 :=
    length_le U l.1 l.2
  refine (sum_le_sum fun l _ => radial_split hs ht hρ (norm_nonneg _) (h l)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [sum_product, mul_assoc (3/(2*ρ)) (variancePrice k)]
  exact mul_le_mul_of_nonneg_left (variance_sum U P H hin) (by positivity)

/-- The extra labels record the actual radial cost and the number of
links below a test radius on the specified output sites. Noise also
pays for the forward shifts required by plaquettes. -/
inductive RadialStep (k : ℕ) (ρ t : ℝ) : Layer → Layer → ℝ → ℝ → ℕ → Prop where
  | apply {n : Axis → ℕ} (hn : ∀ i, NeZero (n i)) (hn' : ∀ i, NeZero (dilate k n i))
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (P : Finset (Box (dilate k n))) (H : Finset (Box n))
      (inverse : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
      (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
      RadialStep k ρ t ⟨_,hn',U,P⟩ ⟨_,hn,V,H⟩ (patchNoise k n U V H)
        (correctionSum k n U H s) (affected k n U H ρ)

variable {ρ t : ℝ} {x y : Layer} {u w : ℝ} {b : ℕ}

theorem RadialStep.forget (h : RadialStep k ρ t x y u w b) : Transition k x y u := by
  cases h with
  | apply hn hn' U V P H hin => exact .apply hn hn' U V P H hin

theorem RadialStep.nonneg (h : RadialStep k ρ t x y u w b) : 0 ≤ u ∧ 0 ≤ w := by
  cases h with
  | apply hn hn' U V P H hin s hs ht =>
    let := hn
    refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    exact sum_nonneg fun l _ =>
      SU2WilsonAveragedNormalizer.radialRemainder_nonneg hs (length_le U l.1 l.2)

theorem RadialStep.bound (h : RadialStep k ρ t x y u w b) (hρ : 0 < ρ) :
    w ≤ 3/(2*ρ)*variancePrice k * squared x + b * (2+3/2*Real.log (1+t)) := by
  cases h with
  | apply hn hn' U V P H hin s hs ht =>
    let := hn
    exact correction_bound U P H hs ht hρ hin

/-- All precisions in [0,t]. The logarithmic term charges only links
below ρ. The remaining term grows at most linearly in the number of
steps and uses the initial action and the realized noises once. -/
theorem correction_history {X : ℕ → Layer} {N W : ℕ → ℝ} {B : ℕ → ℕ}
    (hk : 1 ≤ k) (hρ : 0 < ρ)
    (h : ∀ j < m, RadialStep k ρ t (X j) (X (j+1)) (N j) (W j) (B j)) :
    ∑ j ∈ range m, W j ≤
      m * (3/(2*ρ)*variancePrice k *
        ((squared (X 0) + noisePrice k * ∑ j ∈ range m, N j) / ratio (scales k))) +
        (∑ j ∈ range m, B j : ℕ) * (2+3/2*Real.log (1+t)) := by
  have hb (j) (hj : j < m) := (h j hj).bound hρ
  have he (j) (hj : j < m) :
      squared (X j) ≤ (squared (X 0) + noisePrice k * ∑ i ∈ range m, N i) / ratio (scales k) := by
    rw [le_div_iff₀ (scales_ratio k),mul_comm]
    have hn := coercive (m := j) (X := X) (N := N) hk
      (fun i hi => (h i (hi.trans hj)).forget)
    refine (le_add_of_nonneg_right (sum_nonneg fun i _ => gain_nn k 4 (scales k) (X i))).trans
      (hn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (price_pos k).le)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj.le)
      fun i hi _ => (h i (mem_range.mp hi)).nonneg.1
  have hv := variancePrice_nn k
  refine (sum_le_sum (s := range m) fun j hj =>
    (hb j (mem_range.mp hj)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (he j (mem_range.mp hj)) (by positivity)) le_rfl)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,Nat.cast_sum]

end CenteredTileBound.Exchange

end Mettapedia.QuantumTheory.YangMills
