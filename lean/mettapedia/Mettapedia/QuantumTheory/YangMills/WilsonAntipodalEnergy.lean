import Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse

/-!
# Energy certificates for an averaged antipodal plaquette

The spherical inequality controls a normalized path penalty by a
second moment in logarithmic coordinates. The final inequalities
in the calibration use a bound for the spread of the four path
families and the rotation of their centers. They keep these
geometric hypotheses separate from the scalar completion of squares.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Real

namespace Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy

lemma sinc_mul_self (x : ℝ) : sinc x * x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h]

lemma sinc_nonneg_pi {x : ℝ} (hx : |x| ≤ π) : 0 ≤ sinc x := by
  have he : sinc |x| = sinc x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, sinc_neg]
  rw [← he]
  by_cases h : |x| = 0
  · simp [h]
  rw [sinc_of_ne_zero h]
  exact div_nonneg (sin_nonneg_of_mem_Icc ⟨abs_nonneg _,hx⟩) (abs_nonneg _)

lemma sinc_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    sinc y ≤ sinc x := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [sinc_zero]; exact sinc_le_one _
  have hp := hx.trans_le hxy
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hp.le,hy⟩)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show 0 ≤ x/y from div_nonneg hx.le hp.le)
    (sub_nonneg.mpr ((div_le_one hp).mpr hxy)) (by ring : x/y + (1 - x/y) = 1)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero, div_mul_cancel₀ _ hp.ne'] at h
  rw [sinc_of_ne_zero hp.ne',sinc_of_ne_zero hx.ne',le_div_iff₀ hx]
  calc
    _ = x/y * sin y := by ring
    _ ≤ _ := h

private theorem cos_support_pos {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) π)
    {x : ℝ} (hx : 0 ≤ x) :
    cos s - sinc s * (x^2-s^2)/2 ≤ cos x := by
  let f := fun t => cos t + sinc s * t^2/2
  have hd (t : ℝ) : HasDerivAt f (-sin t + sinc s*t) t := by
    convert (Real.hasDerivAt_cos t).add ((((hasDerivAt_id' t).pow 2).const_mul
      (sinc s)).div_const 2) using 1
    all_goals first | rfl | ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) π) : f s ≤ f y := by
    rcases le_total s y with h|h
    · have hmon : MonotoneOn f (Set.Icc s π) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s π) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hst := interior_subset ht
        have hle := sinc_anti hs.1 hst.1 hst.2
        nlinarith only [mul_le_mul_of_nonneg_right hle (hs.1.trans hst.1), sinc_mul_self t]
      exact hmon ⟨le_rfl,hs.2⟩ ⟨h,hy.2⟩ h
    · have hmon : AntitoneOn f (Set.Icc (0:ℝ) s) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hst := interior_subset ht
        have hle := sinc_anti hst.1 hst.2 hs.2
        nlinarith only [mul_le_mul_of_nonneg_right hle hst.1, sinc_mul_self t]
      exact hmon ⟨hy.1,h⟩ ⟨hs.1,le_rfl⟩ h
  have hl : f s ≤ f x := by
    rcases le_total x π with hx'|hx'
    · exact hi ⟨hx,hx'⟩
    refine le_trans (hi ⟨pi_pos.le,le_rfl⟩) ?_
    have hp := sinc_nonneg_pi (show |s| ≤ π by rw [abs_of_nonneg hs.1]; exact hs.2)
    unfold f
    rw [cos_pi]
    gcongr
    · exact neg_one_le_cos _
  unfold f at hl
  linarith

/-- Global support even for angle lifts beyond a principal interval. -/
theorem cos_support {s : ℝ} (hs : |s| ≤ π) (x : ℝ) :
    cos s - sinc s * (x^2-s^2)/2 ≤ cos x := by
  have h := cos_support_pos (s := |s|) ⟨abs_nonneg s,hs⟩ (abs_nonneg x)
  rw [cos_abs,cos_abs,sq_abs,sq_abs] at h
  rcases le_total 0 s with hp|hp
  · rwa [abs_of_nonneg hp] at h
  · rwa [abs_of_nonpos hp,sinc_neg] at h


/-- For path angle x use the actual direction cosine h. The coefficient
of the signed radial component h*x vanishes on centering. -/
theorem sphere_support {s : ℝ} (hs : |s| ≤ π) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    cos s - sinc s * x^2/2 - sin s * (h*x) ≤ cos s*cos x - h*sin s*sin x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have ha := mul_le_mul_of_nonneg_left (cos_support hs (s+x))
    (show 0 ≤ (1+h)/2 by linarith)
  have hb := mul_le_mul_of_nonneg_left (cos_support hs (s-x))
    (show 0 ≤ (1-h)/2 by linarith)
  rw [cos_add] at ha
  rw [cos_sub] at hb
  linarith only [ha,hb,congrArg (fun y : ℝ => y*(h*x)) (sinc_mul_self s)]

/-- Price per unit of angular variance at a comparison point c. -/
def variancePrice (b c : ℝ) := 4*sin ((b-c)/2)*sinc ((π-b-c)/2)

def component (b x h : ℝ) := cos b*cos x + h*sin b*sin x

lemma component_difference {b c : ℝ} (hbc : c ≤ b) (hgap : b-c ≤ 2*π)
    (hs : |(π-b-c)/2| ≤ π) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    4*(cos c-cos b) - variancePrice b c * x^2 -
      8*sin ((b-c)/2)*sin ((π-b-c)/2)*(h*x) ≤
    4*(component c x h-component b x h) := by
  have hp := sin_nonneg_of_mem_Icc (show (b-c)/2 ∈ Set.Icc (0:ℝ) π from
    ⟨by linarith, by linarith⟩)
  have ht := mul_le_mul_of_nonneg_left (sphere_support hs hh x)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hp)
  have h1 : cos c - cos b = 2*sin ((b-c)/2)*cos ((π-b-c)/2) := by
    rw [cos_sub_cos, show (c-b)/2 = -((b-c)/2) by ring, sin_neg,
      show (π-b-c)/2 = π/2 - (c+b)/2 by ring, cos_pi_div_two_sub]
    ring
  have h2 : sin c - sin b = -2*sin ((b-c)/2)*sin ((π-b-c)/2) := by
    rw [sin_sub_sin,show (c-b)/2 = -((b-c)/2) by ring,sin_neg,
      show (π-b-c)/2 = π/2 - (c+b)/2 by ring, sin_pi_div_two_sub]
    ring
  unfold component variancePrice
  linarith only [ht, congrArg (fun y : ℝ => y * (cos x-1)) h1,
    congrArg (fun y : ℝ => h * y * sin x) h2]

open scoped Quaternion InnerProductSpace
open StrongCouplingCrossing (Link)
open MaxwellAveragedBlock (Cell)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths

lemma mean_projection {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) (v : SU2) :
    pairing v (mean U l) =
      (∑ i, pairing v (quaternion (path U l i))) / 16 := by
  rw [mean]
  simp only [pairing, real_inner_smul_right, inner_sum]
  ring

/-- The full quaternion mean is kept. A test direction and centered
angle data supply the two scalar projections. No restriction on the
other two components is needed. -/
theorem kernel_support {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (v w : SU2) {b c : ℝ} (hbc : c ≤ b) (hgap : b-c ≤ 2*π)
    (hs : |(π-b-c)/2| ≤ π)
    (x h : Cell 4 → ℝ) (hh : ∀ i, |h i| ≤ 1) (h0 : ∑ i, h i * x i = 0)
    (hv : ∀ i, pairing v (quaternion (path U l i)) = component b (x i) (h i))
    (hw : ∀ i, pairing w (quaternion (path U l i)) = component c (x i) (h i)) :
    4*(cos c-cos b) - variancePrice b c * ((∑ i, x i ^ 2) / 16) ≤
    4*(‖mean U l‖ - pairing v (mean U l)) := by
  have hu := (abs_le.mp (abs_pairing_le w (mean U l))).2
  rw [mean_projection] at hu ⊢
  simp_rw [hw] at hu
  simp_rw [hv]
  have hl := sum_le_sum (s := (univ : Finset (Cell 4))) (fun i _ =>
    component_difference hbc hgap hs (hh i) (x i))
  have hc : Fintype.card (Cell 4) = 16 := by simp [Cell]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, hc, h0, nsmul_eq_mul] at hl
  push_cast at hl
  linarith only [hu,hl]



/-- The measured squared spread of the 16 paths about each center. -/
def spread (x : Cell 4 → ℝ) : ℝ := (∑ i, x i ^ 2) / 16

/-- An affine support from one interval of the angular certificate. -/
def SupportLine (L price k loss : ℝ) : Prop :=
  ∀ b ∈ Set.Icc (0:ℝ) π, ∀ v ∈ Set.Icc (0:ℝ) (183/1000*L),
    ∃ c ∈ Set.Icc (0:ℝ) b,
      price*b - loss - k*v ≤ 4*(cos c-cos b) - variancePrice b c*v

theorem kernel_line {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (v : SU2) {b L price k loss : ℝ}
    (line : SupportLine L price k loss)
    (hb : b ∈ Set.Icc (0:ℝ) π)
    (x h : Cell 4 → ℝ) (hh : ∀ i, |h i| ≤ 1) (h0 : ∑ i, h i * x i = 0)
    (hx : spread x ≤ 183/1000*L)
    (hv : ∀ i, pairing v (quaternion (path U l i)) = component b (x i) (h i))
    (hw : ∀ c ∈ Set.Icc (0:ℝ) b, ∃ w : SU2,
      ∀ i, pairing w (quaternion (path U l i)) = component c (x i) (h i)) :
    price*b - loss - k*spread x ≤ 4*(‖mean U l‖ - pairing v (mean U l)) := by
  obtain ⟨c,hc,hline⟩ := line b hb _ ⟨by unfold spread; positivity,hx⟩
  obtain ⟨w,hw⟩ := hw c hc
  refine hline.trans (kernel_support U l v w hc.2 ?_ ?_ x h hh h0 hv hw)
  · linarith [hb.2,hc.1,pi_pos]
  · rw [abs_le]
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2,pi_pos]

/-- A diagonal term left over after completing the square in the
unmeasured curl directions. -/
def diagonal (s k : ℝ) := s - 316/1000*k
def schur (s k : ℝ) := s - 166/10000*k - (455/10000*k)^2 / diagonal s k

lemma quadratic_price {s k : ℝ} (hd : 0 < diagonal s k) (he : 0 < schur s k)
    (p a t : ℝ) :
    -(487/1000*p)^2 / (4*schur s k) ≤
      s*(a^2+t^2) - 487/1000*p*a -
        k*(166/10000*a^2 + 91/1000*a*t + 316/1000*t^2) := by
  have ha : -(487/1000*p)^2 / (4*schur s k) ≤ schur s k*a^2-487/1000*p*a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*schur s k*a-487/1000*p)]
  refine ha.trans ?_
  have h : 0 ≤ (diagonal s k*t - 455/10000*k*a)^2 / diagonal s k :=
    div_nonneg (sq_nonneg _) hd.le
  have hi : (diagonal s k*t - 455/10000*k*a)^2 / diagonal s k =
      s*(a^2+t^2)-k*(166/10000*a^2+91/1000*a*t+316/1000*t^2)-schur s k*a^2 := by
    unfold schur
    field_simp
    unfold diagonal
    ring
  linarith only [hi,h]

/-- The scalar certificate. A version for near alignment is obtained
by adding the defect to S or reducing the target. -/
theorem antipodal_bound {S p k loss s intercept a t threshold : ℝ}
    (m b v : Fin 4 → ℝ) (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hd : 0 < diagonal s k) (he : 0 < schur s k)
    (hf : intercept + s*(a^2+t^2) ≤ S)
    (hang : π-487/1000*a ≤ ∑ i, b i)
    (hvar : ∑ i, v i ≤ 166/10000*a^2+91/1000*a*t+316/1000*t^2)
    (hl : ∀ i, p*b i-loss-k*v i ≤ 4*m i)
    (hc : threshold ≤ intercept + p*π-4*loss-(487/1000*p)^2/(4*schur s k)) :
    threshold ≤ S+4*∑ i, m i := by
  have h := sum_le_sum (s := univ) (fun i _ => hl i)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  have hq := quadratic_price hd he p a t
  rw [neg_div] at hq
  linarith only [hf,h,hc,mul_le_mul_of_nonneg_left hang hp,
    mul_le_mul_of_nonneg_left hvar hk,hq]


end Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
