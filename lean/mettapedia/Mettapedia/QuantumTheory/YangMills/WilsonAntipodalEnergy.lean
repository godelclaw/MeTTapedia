import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse
import Mettapedia.QuantumTheory.YangMills.WilsonPathDispersion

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

/-- A tangent at a free squared radius, used to retain the convex
improvement at substantial angular spread. -/
theorem sphere_moment {s t : ℝ} (ht : |t| ≤ π) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    cos t - sinc t * (s^2+x^2-t^2+2*s*(h*x))/2 ≤
      cos s*cos x - h*sin s*sin x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have ha := mul_le_mul_of_nonneg_left (cos_support ht (s+x))
    (show 0 ≤ (1+h)/2 by linarith)
  have hb := mul_le_mul_of_nonneg_left (cos_support ht (s-x))
    (show 0 ≤ (1-h)/2 by linarith)
  rw [cos_add] at ha
  rw [cos_sub] at hb
  linarith only [ha,hb]

/-- For path angle x use the actual direction cosine h. The coefficient
of the signed radial component h*x vanishes on centering. -/
theorem sphere_support {s : ℝ} (hs : |s| ≤ π) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    cos s - sinc s * x^2/2 - sin s * (h*x) ≤ cos s*cos x - h*sin s*sin x := by
  have m := sphere_moment (s := s) hs hh x
  linarith only [m,congrArg (fun y : ℝ => y*(h*x)) (sinc_mul_self s)]

/-- Price per unit of angular variance at a comparison point c. -/
def variancePrice (b c : ℝ) := 4*sin ((b-c)/2)*sinc ((π-b-c)/2)

def component (b x h : ℝ) := cos b*cos x + h*sin b*sin x

private lemma component_pair (b c : ℝ) :
    cos c - cos b = 2*sin ((b-c)/2)*cos ((π-b-c)/2) ∧
    sin c - sin b = -2*sin ((b-c)/2)*sin ((π-b-c)/2) := by
  have h1 : cos c - cos b = 2*sin ((b-c)/2)*cos ((π-b-c)/2) := by
    rw [cos_sub_cos, show (c-b)/2 = -((b-c)/2) by ring, sin_neg,
      show (π-b-c)/2 = π/2 - (c+b)/2 by ring, cos_pi_div_two_sub]
    ring
  have h2 : sin c - sin b = -2*sin ((b-c)/2)*sin ((π-b-c)/2) := by
    rw [sin_sub_sin,show (c-b)/2 = -((b-c)/2) by ring,sin_neg,
      show (π-b-c)/2 = π/2 - (c+b)/2 by ring, sin_pi_div_two_sub]
    ring
  exact ⟨h1,h2⟩

lemma component_difference {b c : ℝ} (hbc : c ≤ b) (hgap : b-c ≤ 2*π)
    (hs : |(π-b-c)/2| ≤ π) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    4*(cos c-cos b) - variancePrice b c * x^2 -
      8*sin ((b-c)/2)*sin ((π-b-c)/2)*(h*x) ≤
    4*(component c x h-component b x h) := by
  have hp := sin_nonneg_of_mem_Icc (show (b-c)/2 ∈ Set.Icc (0:ℝ) π from
    ⟨by linarith, by linarith⟩)
  have ht := mul_le_mul_of_nonneg_left (sphere_support hs hh x)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hp)
  obtain ⟨h1,h2⟩ := component_pair b c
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

/-- Joint lower envelope in angle and variance on a single link.
The direction cosines may differ on all sixteen paths. -/
theorem kernel_moment {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (v w : SU2) {b c : ℝ} (hbc : c ≤ b) (hgap : b-c ≤ 2*π)
    (x h : Cell 4 → ℝ) (hh : ∀ i, |h i| ≤ 1) (h0 : ∑ i, h i * x i = 0)
    (ht : √(((π-b-c)/2)^2 + spread x) ≤ π)
    (hv : ∀ i, pairing v (quaternion (path U l i)) = component b (x i) (h i))
    (hw : ∀ i, pairing w (quaternion (path U l i)) = component c (x i) (h i)) :
    8*sin ((b-c)/2)*cos (√(((π-b-c)/2)^2 + spread x)) ≤
    4*(‖mean U l‖ - pairing v (mean U l)) := by
  let s := (π-b-c)/2
  let t := √(s^2 + spread x)
  have tt : |t| ≤ π := by rwa [abs_of_nonneg (sqrt_nonneg _)]
  have te : t^2 = s^2 + spread x := sq_sqrt (by unfold spread; positivity)
  obtain ⟨h1,h2⟩ := component_pair b c
  change cos c - cos b = 2*sin ((b-c)/2)*cos s at h1
  change sin c - sin b = -2*sin ((b-c)/2)*sin s at h2
  have hp := sin_nonneg_of_mem_Icc (show (b-c)/2 ∈ Set.Icc (0:ℝ) π from
    ⟨by linarith, by linarith⟩)
  have hr (i : Cell 4) :
      2*sin ((b-c)/2) * (cos t - sinc t *
        (x i^2 - spread x + 2*s*(h i*x i))/2) ≤
      component c (x i) (h i) - component b (x i) (h i) := by
    have H := mul_le_mul_of_nonneg_left (sphere_moment (s := s) tt (hh i) (x i))
      (show 0 ≤ 2*sin ((b-c)/2) by positivity)
    rw [te] at H
    unfold component
    linarith only [H, congrArg (fun y : ℝ => y * cos (x i)) h1,
      congrArg (fun y : ℝ => h i * y * sin (x i)) h2]
  have hl := sum_le_sum (s := univ) (fun i _ => hr i)
  have hc : Fintype.card (Cell 4) = 16 := by simp [Cell]
  have hx : (∑ i, x i ^ 2) = 16 * spread x := by unfold spread; ring
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_univ,
    hc, h0, hx, nsmul_eq_mul] at hl
  push_cast at hl
  have hu := (abs_le.mp (abs_pairing_le w (mean U l))).2
  rw [mean_projection] at hu ⊢
  simp_rw [hw] at hu
  simp_rw [hv]
  change 8*sin ((b-c)/2)*cos t ≤ _
  linarith only [hu,hl]

/-- A price for four possibly unequally charged links. The distinguished
index is the one at maximal variance in the finite certificate. -/
theorem four_price {S p k₁ k₂ A B H L θ φ threshold : ℝ}
    (b v loss cost : Fin 4 → ℝ) (j : Fin 4) (hp : 0 ≤ p) (hk : 0 < k₂)
    (hB : 0 < B) (hang : θ-φ ≤ ∑ i, b i)
    (hgram : (∑ i, v i) + A*v j + B*φ^2 ≤ H*L)
    (hkernel : ∀ i, p*b i - loss i - k₂*v i -
      (if i = j then (k₁-k₂)*v j else 0) ≤ cost i)
    (hprice : threshold ≤ S + p*θ - (∑ i, loss i) - k₂*H*L -
      (k₁-(1+A)*k₂)*v j - p^2/(4*B*k₂)) :
    threshold ≤ S + ∑ i, cost i := by
  have h := sum_le_sum (s := univ) (fun i _ => hkernel i)
  simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at h
  have hq : p*φ - k₂*B*φ^2 ≤ p^2/(4*B*k₂) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*k₂*B*φ-p)]
  linarith only [h, hprice, hq, mul_le_mul_of_nonneg_left hang hp,
    mul_le_mul_of_nonneg_left hgram hk.le]

section Incidence
open StrongCouplingCrossing
variable {d n : ℕ}

private def axes (p : Plaquette d n) (i j : Fin d) : Prop :=
  p.2.val = (i,j) ∨ p.2.val = (j,i)

private lemma edge_location {p : Plaquette d n} {l : Link d n} (hl : l ∈ support p) :
    ∃ k, axes p l.2 k ∧ (l.1 = p.1 ∨ l.1 = p.1 + step k) := by
  obtain ⟨i,-,rfl⟩ := mem_image.mp hl
  fin_cases i
  · exact ⟨p.2.val.2,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨p.2.val.1,Or.inr rfl,Or.inr rfl⟩
  · exact ⟨p.2.val.2,Or.inl rfl,Or.inr rfl⟩
  · exact ⟨p.2.val.1,Or.inr rfl,Or.inl rfl⟩

private lemma plane_unique {p q : Plaquette d n} {a b : Fin d}
    (h : axes p a b) (h' : axes q a b) : p.2 = q.2 := by
  have hp := p.2.property
  have hq := q.2.property
  apply Subtype.ext
  rcases h with h|h <;> rcases h' with h'|h' <;>
    rw [h] at hp <;> rw [h'] at hq <;> first | exact h.trans h'.symm | exact (lt_asymm hp hq).elim

private lemma parallel_location {p : Plaquette d n} {l m : Link d n}
    (hl : l ∈ support p) (hm : m ∈ support p) (he : l.2 = m.2) (hne : l ≠ m) :
    ∃ i, axes p l.2 i ∧
      ((p.1 = l.1 ∧ m.1 = l.1 + step i) ∨ (p.1 = m.1 ∧ l.1 = m.1 + step i)) := by
  obtain ⟨i,hi,hu⟩ := edge_location hl
  obtain ⟨j,hj,hv⟩ := edge_location hm
  rw [← he] at hj
  have hij : i = j := by
    rcases hi with h|h <;> rcases hj with h'|h' <;> obtain ⟨ha,hb⟩ := Prod.mk.inj
      (h.symm.trans h') <;> exact (by first | exact ha | exact hb | exact ha.trans hb | exact hb.trans ha)
  subst j
  refine ⟨i,hi,?_⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hne (Prod.ext (hu.trans hv.symm) he)).elim
  · exact .inl ⟨hu.symm, by rw [hu,hv]⟩
  · exact .inr ⟨hv.symm, by rw [hu,hv]⟩
  · exact (hne (Prod.ext (hu.trans hv.symm) he)).elim

private lemma step_distinct (i j : Fin d) (x y : Site d n)
    (hu : x = y + step i) (hv : y = x + step j) : False := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  have h : (step i + step j : Site d n) = 0 := by
    apply add_left_cancel (a := y)
    rw [← add_assoc,← hu,← hv,add_zero]
  have hi := congrFun h i
  by_cases e : i = j
  · subst j
    have hc : ((2 : ℕ) : ZMod (n+3)) = 0 := by simpa [step,one_add_one_eq_two] using hi
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 (n+3)).mp hc)
    omega
  · simp [step,e] at hi

private lemma step_same {i j : Fin d} (h : (step i : Site d n) = step j) :
    i = j := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  by_contra he
  have := congrFun h i
  simp [step,he] at this

private lemma corners {p : Plaquette d n} {l m : Link d n}
    (hl : l ∈ support p) (hm : m ∈ support p) (he : l.2 ≠ m.2) :
    axes p l.2 m.2 ∧ ∀ k, p.1 k = if k = m.2 then m.1 k else l.1 k := by
  obtain ⟨i,hi,hu⟩ := edge_location hl
  obtain ⟨j,hj,-⟩ := edge_location hm
  have hi' : i = m.2 := by
    rcases hi with h|h <;> rcases hj with h'|h' <;> obtain ⟨ha,hb⟩ := Prod.mk.inj
      (h.symm.trans h') <;> first | exact ha | exact hb | exact (he ha).elim | exact (he hb).elim
  subst i
  refine ⟨hi,fun k => ?_⟩
  split_ifs with h
  · subst k
    exact (support_parallel_coordinate _ _ hm).symm
  · rcases hu with hu|hu <;> simp [hu,step,h]

/-- Two distinct elementary faces share at most one unoriented link.
The parallel case uses the torus side condition at the two-step return. -/
theorem one_common_link {p q : Plaquette d n} (hne : p ≠ q) :
    (support p ∩ support q).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro l hl m hm
  obtain ⟨hp,hq⟩ := mem_inter.mp hl
  obtain ⟨hp',hq'⟩ := mem_inter.mp hm
  by_contra hn
  apply hne
  by_cases hd : l.2 = m.2
  · obtain ⟨i,hi,hu⟩ := parallel_location hp hp' hd hn
    obtain ⟨j,hj,hv⟩ := parallel_location hq hq' hd hn
    rcases hu with ⟨u,hu⟩|⟨u,hu⟩ <;> rcases hv with ⟨v,hv⟩|⟨v,hv⟩
    · have h := step_same (add_left_cancel (hu.symm.trans hv))
      subst j
      exact Prod.ext (u.trans v.symm) (plane_unique hi hj)
    · exact (step_distinct _ _ _ _ hu hv).elim
    · exact (step_distinct _ _ _ _ hu hv).elim
    · have h := step_same (add_left_cancel (hu.symm.trans hv))
      subst j
      exact Prod.ext (u.trans v.symm) (plane_unique hi hj)
  · obtain ⟨hi,hu⟩ := corners hp hp' hd
    obtain ⟨hj,hv⟩ := corners hq hq' hd
    exact Prod.ext (funext fun k => (hu k).trans (hv k).symm) (plane_unique hi hj)

def users (A : Finset (Plaquette d n)) (l : Link d n) : ℕ :=
  (A.filter fun p => l ∈ support p).card

/-- At most seven total uses of the four links by at most four faces. -/
theorem four_incidence {A : Finset (Plaquette d n)} {p : Plaquette d n}
    (hp : p ∈ A) (ha : A.card ≤ 4) : (∑ l ∈ support p, users A l) ≤ 7 := by
  have hid : (∑ l ∈ support p, users A l) =
      ∑ q ∈ A, (support p ∩ support q).card := by
    unfold users
    conv_lhs => arg 2; ext l; rw [← Nat.cast_id (A.filter _).card, ← sum_boole]
    rw [sum_comm]
    simp
  rw [hid,← add_sum_erase _ _ hp]
  have he : ∑ q ∈ A.erase p, (support p ∩ support q).card ≤ ∑ _q ∈ A.erase p, 1 := by
    exact sum_le_sum fun q hq => one_common_link (ne_of_mem_erase hq).symm
  rw [inter_self]
  simp [card_erase_of_mem hp] at he
  have := card_support_le p
  omega

open SU2WilsonAveragedClassical

def sharedCost (A : Finset (Plaquette 4 n)) (V : Field n) (U : Field (doubleIndex n))
    (p : Plaquette 4 n) : ℝ :=
  SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
    ∑ l ∈ support p, 16 * (‖mean U l‖ - pairing (V l) (mean U l)) / users A l

/-- Each kernel penalty is divided among its users. With four distinct
faces this spends at most the actual joint action once. -/
theorem shared_cost_sum (A : Finset (Plaquette 4 n)) (ha : A.card ≤ 4)
    (V : Field n) (U : Field (doubleIndex n)) :
    ∑ p ∈ A, sharedCost A V U p ≤ 4 * classicalAction 4 V U := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  have hs : 0 ≤ S := by
    unfold S SU2WilsonAssembly.ScaleTwo.totalAction
    rw [ContinuousMap.sum_apply]
    exact sum_nonneg fun p _ => WilsonCollectiveResponse.energy_nonneg V U (.inl p)
  let c := fun l => 16 * (‖mean U l‖ - pairing (V l) (mean U l))
  have hi : ∑ p ∈ A, ∑ l ∈ support p, c l / users A l ≤ ∑ l, c l := by
    have hu (p : Plaquette 4 n) : (∑ l ∈ support p, c l / users A l) =
        ∑ l, if l ∈ support p then c l / users A l else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp_rw [hu]
    rw [sum_comm]
    apply sum_le_sum
    intro l _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (users A l : ℝ) * (c l / users A l) ≤ c l
    by_cases h : (users A l : ℝ) = 0
    · rw [h,zero_mul]
      exact mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
        (sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2)
    · rw [mul_div_cancel₀ _ h]
  have hi' : (∑ l, c l) = 16*softPenalty V U := by simp only [c,softPenalty,mul_sum]
  have hac : (A.card : ℝ) ≤ 4 := by exact_mod_cast ha
  unfold sharedCost classicalAction
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change A.card * S + (∑ p ∈ A, ∑ l ∈ support p, c l / users A l) ≤
    4 * (S + 4 * softPenalty V U)
  linarith only [mul_le_mul_of_nonneg_right hac hs,hi,hi']

theorem four_budget {A : Finset (Plaquette 4 n)} (ha : A.card ≤ 4)
    (V : Field n) (U : Field (doubleIndex n)) (R : Plaquette 4 n → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p ∈ A, (∑ l ∈ support p, users A l) ≤ 7 →
      4*R p ≤ b * sharedCost A V U p) :
    ∑ p ∈ A, R p ≤ b * classicalAction 4 V U := by
  have hs := sum_le_sum (s := A) fun p hp => h p hp (four_incidence hp ha)
  rw [← mul_sum, ← mul_sum] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (shared_cost_sum A ha V U) hb]

end Incidence


section Surfaces

open StrongCouplingCrossing

/-- Dual price on the *whole* angular interval. The endpoint term
is essential when the interior stationary point ceases to dominate. -/
def dual (r : ℝ) : ℝ := max (r * arcsin r + √(1 - r^2) - 1) (r * π - 2)

theorem angular_dual {r x : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) π) :
    r*x - dual r ≤ 1 - cos x := by
  let f := fun t => r*t + Real.cos t - 1
  let s := arcsin r
  have hs : 0 ≤ s := arcsin_nonneg.mpr hr.1
  have hs' : s ≤ π/2 := arcsin_le_pi_div_two _
  have hsin : sin s = r := sin_arcsin (by linarith [hr.1]) hr.2
  have hd (t) : HasDerivAt f (r - sin t) t := by
    simpa [f,sub_eq_add_neg] using
      ((((hasDerivAt_id' t).const_mul r).add (Real.hasDerivAt_cos t)).sub_const 1)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hle : f x ≤ max (f s) (f π) := by
    rcases le_total x s with h|h
    · have hmon : MonotoneOn f (Set.Icc 0 s) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hst := interior_subset ht
        exact sub_nonneg.mpr ((sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hst.1,pi_pos]) hs' hst.2).trans_eq hsin)
      exact le_max_of_le_left (hmon ⟨hx.1,h⟩ ⟨hs,le_rfl⟩ h)
    rcases le_total x (π-s) with hx'|hx'
    · have hmon : AntitoneOn f (Set.Icc s (π-s)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s (π-s)) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hst := interior_subset ht
        apply sub_nonpos.mpr
        rw [← hsin]
        rcases le_total t (π/2) with h1|h1
        · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hst.1
        · rw [← sin_pi_sub t]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
            (by linarith) (by linarith [hst.2])
      exact le_max_of_le_left (hmon ⟨le_rfl,by linarith⟩ ⟨h,hx'⟩ h)
    · have hmon : MonotoneOn f (Set.Icc (π-s) π) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (π-s) π) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hst := interior_subset ht
        apply sub_nonneg.mpr
        rw [← sin_pi_sub t,← hsin]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hst.2,pi_pos]) hs'
          (by linarith [hst.1])
      exact le_max_of_le_right (hmon ⟨hx',hx.2⟩ ⟨by linarith,le_rfl⟩ hx.2)
  have hmax : max (f s) (f π) = dual r := by
    unfold f s dual
    rw [cos_arcsin,cos_pi]
    congr 1
    ring
  rw [hmax] at hle
  unfold f at hle
  linarith

/-- Intrinsic distance on the quaternion sphere. -/
def arc (u v : SU2) : ℝ := arccos (pairing u (quaternion v))

lemma arc_mem (u v : SU2) : arc u v ∈ Set.Icc (0:ℝ) π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

lemma arc_inner (u v : SU2) :
    arc u v = InnerProductGeometry.angle (quaternion u) (quaternion v) := by
  simp [InnerProductGeometry.angle,arc,pairing,norm_quaternion]

lemma arc_cos (u v : SU2) : cos (arc u v) = pairing u (quaternion v) := by
  rw [arc_inner,InnerProductGeometry.cos_angle,norm_quaternion,norm_quaternion,
    one_mul,div_one,pairing]

lemma arc_triangle (u v w : SU2) : arc u w ≤ arc u v + arc v w := by
  simp only [arc_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

lemma arc_frame (a b u v : SU2) : arc (a*u*b⁻¹) (a*v*b⁻¹) = arc u v := by
  unfold arc
  rw [← frame_quaternion,pairing_frame]

lemma arc_mul (u v x y : SU2) : arc (u*v) (x*y) ≤ arc u x + arc v y := by
  have h := arc_triangle (u*v) (x*v) (x*y)
  rwa [show arc (u*v) (x*v) = arc u x by simpa using arc_frame 1 v⁻¹ u x,
    show arc (x*v) (x*y) = arc v y by simpa using arc_frame x 1 v y] at h

lemma arc_inv (u v : SU2) : arc u⁻¹ v⁻¹ = arc u v := by
  have h := arc_frame v u⁻¹ u⁻¹ v⁻¹
  rw [← h]
  simp only [inv_inv, mul_inv_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [arc_inner, arc_inner, InnerProductGeometry.angle_comm]

lemma arc_holonomy (u v : Fin 4 → SU2) :
    arc (holonomy u) 1 ≤ arc (holonomy v) 1 + ∑ i, arc (u i) (v i) := by
  have h₁ := arc_mul (u 0) (u 1) (v 0) (v 1)
  have h₂ := arc_mul (u 0*u 1) (u 2)⁻¹ (v 0*v 1) (v 2)⁻¹
  have h₃ := arc_mul (u 0*u 1*(u 2)⁻¹) (u 3)⁻¹ (v 0*v 1*(v 2)⁻¹) (v 3)⁻¹
  rw [arc_inv] at h₂ h₃
  have h := arc_triangle (holonomy u) (holonomy v) 1
  unfold holonomy at h ⊢
  rw [Fin.sum_univ_four]
  linarith only [h,h₁,h₂,h₃]

variable {n : ℕ}

def translatedAngle (p : Plaquette 4 n) (U : Field (doubleIndex n)) (x : Cell 4) :=
  arc (holonomy fun i => path U (linkAt p i) x) 1

/-- Dualize the average of translated loops against a given collection
of fine-face weights. The geometric filling enters only through hf. -/
theorem surface_charge {κ : Type*} [Fintype κ]
    (p : Plaquette 4 n) (U : Field (doubleIndex n)) (f w : κ → ℝ)
    (hf : (∑ x, translatedAngle p U x) / 16 ≤ ∑ j, w j * f j)
    (hang : ∀ j, f j ∈ Set.Icc (0:ℝ) π)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ j, r*w j ∈ Set.Icc (0:ℝ) 1) :
    r * ((∑ x, translatedAngle p U x) / 16) - ∑ j, dual (r*w j) ≤
    ∑ j, (1 - cos (f j)) := by
  have h := sum_le_sum (s := univ) (fun j _ => angular_dual (hw j) (hang j))
  simp only [sum_sub_distrib,mul_assoc, ← mul_sum] at h
  simp only [sum_sub_distrib]
  linarith only [h, mul_le_mul_of_nonneg_left hf hr]

/-- Every length defect is counted at its actual edge weight. -/
theorem mean_angle_charge (l : Link 4 n) (U : Field (doubleIndex n)) (v : SU2)
    {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hle : r ≤ k) :
    r * ((∑ x, arc v (path U l x)) / 16) - k * dual (r/k) ≤
    k * (‖mean U l‖ - pairing v (mean U l)) + k * (1 - ‖mean U l‖) := by
  have h := sum_le_sum (s := (univ : Finset (Cell 4))) (fun x _ =>
    angular_dual (show r/k ∈ Set.Icc (0:ℝ) 1 from
      ⟨div_nonneg hr hk.le, (div_le_one hk).mpr hle⟩) (arc_mem v (path U l x)))
  have hc : Fintype.card (Cell 4) = 16 := by simp [Cell]
  simp only [arc_cos,sum_sub_distrib,sum_const,card_univ,hc,← mul_sum,nsmul_eq_mul] at h
  push_cast at h
  rw [mean_projection]
  have hw := mul_le_mul_of_nonneg_left h hk.le
  rw [mul_sub,← mul_assoc k (r/k),mul_div_cancel₀ _ hk.ne'] at hw
  linarith only [hw]

/-- Surface calibration for the actual ordered SU(2) mean. This applies
both to the one-plaquette penalty and to shared penalties. -/
theorem calibrated_budget (p : Plaquette 4 n) (V : Field n) (U : Field (doubleIndex n))
    (k : Fin 4 → ℝ) {r S loss : ℝ} (hr : 0 ≤ r)
    (hk : ∀ i, 0 < k i) (hle : ∀ i, r ≤ k i)
    (hf : r * ((∑ x, translatedAngle p U x)/16) - loss ≤ S) :
    r * arc (holonomy fun i => V (linkAt p i)) 1 - loss -
      (∑ i, k i * dual (r/k i)) - ∑ i, k i * (1-‖mean U (linkAt p i)‖) ≤
    S + ∑ i, k i * (‖mean U (linkAt p i)‖ -
      pairing (V (linkAt p i)) (mean U (linkAt p i))) := by
  let v := fun i => V (linkAt p i)
  have hc : Fintype.card (Cell 4) = 16 := by simp [Cell]
  have h := sum_le_sum (s := (univ : Finset (Cell 4))) (fun x _ =>
    arc_holonomy v (fun i => path U (linkAt p i) x))
  rw [sum_const,card_univ,hc,nsmul_eq_mul,sum_add_distrib,sum_comm] at h
  have hm := sum_le_sum (s := univ) (fun i _ =>
    mean_angle_charge (linkAt p i) U (v i) hr (hk i) (hle i))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_div] at hm
  unfold v at hm h
  unfold translatedAngle at hf
  push_cast at h
  linarith only [hm,hf,mul_le_mul_of_nonneg_left h hr]

/-- If the simultaneous strip estimate holds on a lift of small fine
action, the total loss of path lengths is at most 3S/2. -/
theorem small_spread {S : ℝ} (r : Fin 4 → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hs : S ≤ 13/100)
    (h : ∑ i, (1 - (r i)^2) ≤ 8/3*S) : ∑ i, (1 - r i) ≤ 3/2*S := by
  have hn (i) : 0 ≤ 1 - (r i)^2 := by
    nlinarith only [(hr i).1,(hr i).2]
  have hr' (i) : 4/5 ≤ r i := by
    have hu := (single_le_sum (f := fun i => 1-(r i)^2)
      (fun i _ => hn i) (mem_univ i)).trans h
    nlinarith only [hu,(hr i).1,hs]
  have hi := sum_le_sum (s := univ) (fun i _ =>
    show 16/9*(1-r i) ≤ 1-(r i)^2 by
      nlinarith only [hr' i,(hr i).2])
  rw [← mul_sum] at hi
  linarith

/-- Scalar part of the small-angle estimate. The two square roots
represent the average filling and the four kernel chords. -/
theorem small_charge {S T D y : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T) (hy : 0 ≤ y)
    (hD : D ≤ 3/2*S)
    (h : √y ≤ √(254/1000*S) + 2*√(T/4+D)) : y ≤ 9*(S+T) := by
  have hu : √(254/1000*S) ≤ 51/100 * √(S+T) := by
    have h₁ := sq_sqrt (show 0 ≤ 254/1000*S by positivity)
    have h₂ := sq_sqrt (show 0 ≤ S+T by positivity)
    nlinarith only [h₁,h₂,hs,ht, sqrt_nonneg (254/1000*S),sqrt_nonneg (S+T)]
  have hv : √(T/4+D) ≤ 123/100 * √(S+T) := by
    refine le_trans (sqrt_le_sqrt (show T/4+D ≤ 3/2*(S+T) by linarith)) ?_
    have h₁ := sq_sqrt (show 0 ≤ 3/2*(S+T) by positivity)
    have h₂ := sq_sqrt (show 0 ≤ S+T by positivity)
    nlinarith only [h₁,h₂,hs,ht,sqrt_nonneg (3/2*(S+T)),sqrt_nonneg (S+T)]
  have hq : √y ≤ 3 * √(S+T) := by linarith [sqrt_nonneg (S+T)]
  have h₂ := sq_sqrt (show 0 ≤ S+T by positivity)
  nlinarith only [sq_sqrt hy,h₂,sq_le_sq' (show -(3*√(S+T)) ≤ √y by
    linarith [sqrt_nonneg (S+T),sqrt_nonneg y]) hq]

end Surfaces


section PathAngles

open StrongCouplingCrossing

/-- All sixteen translations as a single vector. Constant tuples form a
copy of the unit quaternions after dividing the norm by four. -/
def pathVector (u : Cell 4 → SU2) : PiLp 2 (fun _ : Cell 4 => Quaternion ℝ) :=
  WithLp.toLp 2 fun i => quaternion (u i)

lemma pathVector_norm (u : Cell 4 → SU2) : ‖pathVector u‖ = 4 := by
  have h : ‖pathVector u‖^2 = 16 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [pathVector,norm_quaternion,Cell]
  nlinarith [norm_nonneg (pathVector u)]

def pathAngle (u v : Cell 4 → SU2) : ℝ :=
  InnerProductGeometry.angle (pathVector u) (pathVector v)

lemma pathAngle_pairing (u v : Cell 4 → SU2) :
    pathAngle u v = arccos ((∑ i, pairing (u i) (quaternion (v i)))/16) := by
  unfold pathAngle InnerProductGeometry.angle
  rw [PiLp.inner_apply,pathVector_norm,pathVector_norm]
  norm_num [pairing,pathVector]

lemma pathAngle_const (u v : SU2) :
    pathAngle (fun _ => u) (fun _ => v) = arc u v := by
  rw [pathAngle_pairing]
  simp [arc,Cell]

lemma pathAngle_frame (a b u v : Cell 4 → SU2) :
    pathAngle (a*u*b⁻¹) (a*v*b⁻¹) = pathAngle u v := by
  simp only [pathAngle_pairing,Pi.mul_apply,Pi.inv_apply,← frame_quaternion,pairing_frame]

lemma pathAngle_mul (u v x y : Cell 4 → SU2) :
    pathAngle (u*v) (x*y) ≤ pathAngle u x + pathAngle v y := by
  have h : pathAngle (u*v) (x*y) ≤ pathAngle (u*v) (x*v) + pathAngle (x*v) (x*y) :=
    InnerProductGeometry.angle_le_angle_add_angle _ _ _
  rwa [show pathAngle (u*v) (x*v) = pathAngle u x by
      simpa using pathAngle_frame 1 v⁻¹ u x,
    show pathAngle (x*v) (x*y) = pathAngle v y by
      simpa using pathAngle_frame x 1 v y] at h

lemma pathAngle_inv (u v : Cell 4 → SU2) :
    pathAngle u⁻¹ v⁻¹ = pathAngle u v := by
  have h := pathAngle_frame v u⁻¹ u⁻¹ v⁻¹
  simp only [inv_inv,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one] at h
  rw [← h]
  unfold pathAngle
  rw [InnerProductGeometry.angle_comm]

def pathLoop (v : Fin 4 → Cell 4 → SU2) : Cell 4 → SU2 :=
  v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹

/-- This comparison pairs paths at the same translation, in holonomy
order. It does not replace a product of means by a mean of products. -/
theorem pathAngle_holonomy (u : Fin 4 → SU2) (v : Fin 4 → Cell 4 → SU2) :
    arc (holonomy u) 1 ≤ pathAngle (pathLoop v) 1 +
      ∑ i, pathAngle (fun _ => u i) (v i) := by
  let w := fun i (_ : Cell 4) => u i
  have h₁ := pathAngle_mul (w 0) (w 1) (v 0) (v 1)
  have h₂ := pathAngle_mul (w 0*w 1) (w 2)⁻¹ (v 0*v 1) (v 2)⁻¹
  have h₃ := pathAngle_mul (w 0*w 1*(w 2)⁻¹) (w 3)⁻¹ (v 0*v 1*(v 2)⁻¹) (v 3)⁻¹
  rw [pathAngle_inv] at h₂ h₃
  have h : pathAngle (pathLoop w) 1 ≤ pathAngle (pathLoop w) (pathLoop v) +
      pathAngle (pathLoop v) 1 :=
    InnerProductGeometry.angle_le_angle_add_angle _ _ _
  rw [← pathAngle_const]
  change pathAngle (pathLoop w) 1 ≤ pathAngle (pathLoop v) 1 + ∑ i, pathAngle (w i) (v i)
  rw [Fin.sum_univ_four]
  unfold pathLoop at h ⊢
  linarith only [h,h₁,h₂,h₃]


/-- The nonpositive half of the cosine has a separate support line.
At zero length of the path mean this argument still charges exactly
one unit of dispersion. -/
theorem dispersion_support {t a r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) π) (hr : r ∈ Set.Icc (0:ℝ) 1) (h : cos a ≤ r) :
    t*a - dual t/2 ≤ 1 - r^2 + 2*(r-cos a) := by
  rcases le_total a (π/2) with ha'|ha'
  ·
    have h' := angular_dual ht (show 2*a ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith [ha.1],by linarith⟩)
    rw [cos_two_mul] at h'
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-r-cos a by linarith [hr.2])
    linarith only [h',hprod]
  · have hs := mul_le_sin (show 0 ≤ a-π/2 by linarith) (show a-π/2 ≤ π/2 by
      linarith [ha.2])
    rw [sin_sub,cos_pi_div_two,sin_pi_div_two] at hs
    have hu : t ≤ 2*(2/π) := ht.2.trans (by
      rw [← mul_div_assoc,le_div_iff₀ pi_pos]; linarith [pi_lt_four])
    have hd : t*π-2 ≤ dual t := le_max_right _ _
    linarith only [hd,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ha'),hs,
      mul_nonneg hr.1 (show 0 ≤ 2-r by linarith [hr.2])]

variable {n : ℕ}

theorem averaged_dispersion_support (l : Link 4 n) (U : Field (doubleIndex n)) (v : SU2)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * pathAngle (fun _ => v) (path U l) - dual t / 2 ≤
    1 - ‖mean U l‖^2 + 2*(‖mean U l‖ - pairing v (mean U l)) := by
  rw [pathAngle_pairing, ← mean_projection]
  have h := abs_le.mp ((abs_pairing_le v (mean U l)).trans (norm_mean_le U l))
  have he := dispersion_support ht
      (show arccos (pairing v (mean U l)) ∈ Set.Icc (0:ℝ) π from
        ⟨arccos_nonneg _,arccos_le_pi _⟩)
      ⟨norm_nonneg _,norm_mean_le U l⟩
      (by rw [cos_arccos h.1 h.2]; exact (abs_le.mp (abs_pairing_le v _)).2)
  rwa [cos_arccos h.1 h.2] at he

/-- Average action of the translated double square. -/
def translatedEnergy (p : Plaquette 4 n) (U : Field (doubleIndex n)) : ℝ :=
  (∑ x, (1-cos (translatedAngle p U x)))/16

theorem pathLoop_cos (p : Plaquette 4 n) (U : Field (doubleIndex n)) :
    1 - cos (pathAngle (pathLoop fun i => path U (linkAt p i)) 1) =
    translatedEnergy p U := by
  let v := pathLoop fun i => path U (linkAt p i)
  have he (x : Cell 4) : cos (translatedAngle p U x) = pairing (v x) (quaternion 1) :=
    arc_cos _ _
  have hn := sum_le_sum (s := univ) (fun x _ => neg_one_le_cos (translatedAngle p U x))
  have hp := sum_le_sum (s := univ) (fun x _ => cos_le_one (translatedAngle p U x))
  have hc : Fintype.card (Cell 4) = 16 := by simp [Cell]
  simp only [sum_const,card_univ,hc,nsmul_eq_mul] at hn hp
  push_cast at hn hp
  rw [pathAngle_pairing]
  change 1-cos (arccos ((∑ x, pairing (v x) (quaternion 1))/16)) = _
  simp only [← he]
  rw [cos_arccos (by linarith) (by linarith)]
  unfold translatedEnergy
  rw [sum_sub_distrib,sum_const,card_univ,hc,nsmul_eq_mul]
  push_cast
  ring

/-- Local high-angle charge with free angular price and tile weight. -/
theorem dispersion_charge (p : Plaquette 4 n) (U : Field (doubleIndex n)) (V : Field n)
    {t a : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hle : t ≤ a) :
    t*arc (holonomy fun i => V (linkAt p i)) 1 - 2*dual t - a*dual (t/a) ≤
    a*translatedEnergy p U + ∑ i, (1 - ‖mean U (linkAt p i)‖^2 +
      2*(‖mean U (linkAt p i)‖ - pairing (V (linkAt p i)) (mean U (linkAt p i)))) := by
  let v := fun i => path U (linkAt p i)
  have hi := sum_le_sum (s := univ) fun i _ =>
    averaged_dispersion_support (linkAt p i) U (V (linkAt p i)) ht
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  push_cast at hi
  have hh := angular_dual (show t/a ∈ Set.Icc (0:ℝ) 1 from
    ⟨div_nonneg ht.1 ha.le,(div_le_one ha).mpr hle⟩)
    (show pathAngle (pathLoop v) 1 ∈ Set.Icc (0:ℝ) π from
      ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩)
  rw [← pathLoop_cos]
  have hu := mul_le_mul_of_nonneg_left hh ha.le
  rw [mul_sub,←mul_assoc,mul_div_cancel₀ _ ha.ne'] at hu
  have hw := mul_le_mul_of_nonneg_left
    (pathAngle_holonomy (fun i => V (linkAt p i)) v) ht.1
  unfold v at hu hw
  linarith only [hu,hi,hw]

end PathAngles



/-- Passage from local dispersion charges to one global budget. Here
`d` is the sum of the four squared length defects on a face and `m`
the sum of its four unscaled kernel penalties. -/
theorem dispersion_budget {ι : Type*} (A : Finset ι) (R y d m : ι → ℝ)
    {S T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hy : ∑ i ∈ A, y i ≤ S) (hd : ∑ i ∈ A, d i ≤ 12*(114/100)*S)
    (hm : ∑ i ∈ A, m i ≤ 6*(T/4))
    (h : ∀ i ∈ A, R i ≤ 83/100*(8/5*y i + d i + 2*m i)) :
    ∑ i ∈ A, R i ≤ 127/10*(S+T) := by
  have hu := sum_le_sum h
  simp only [← mul_sum, sum_add_distrib] at hu
  linarith only [hu, hs, ht, hy, hd, hm]

/-- At these prices the descending high-angle line stays below the
charge with room at both endpoints. -/
theorem high_angle_price {R θ H : ℝ} (hθ : θ ≤ π)
    (ht : 4*R ≤ 5159/1000 - 29/10*(π-θ))
    (hu : 15558/10000 - 724/1000*(π-θ) ≤ H) : R ≤ 83/100*H := by
  linarith only [hθ,ht,hu]



/-- The cheaper of two one-face comparisons can be used before
spending any of the shared edge penalties. -/
theorem four_trial {P U d E : ℝ} (hd : d ≤ U) (h : 3*U+5/1000 ≤ 4*P)
    (he : d ≤ E+1/1000) : 4*(d-P)+4/1000 ≤ E := by
  linarith only [hd,h,he]

/-- Price choices for the three possible maximal degrees, including
the case of a fourfold shared edge. -/
theorem four_dispersion {D E L R : ℝ} (hL : 0 ≤ L)
    (h : (D ≤ 618/10000 ∧ 60249/10000 - 290/100*L - 14*D ≤ E) ∨
         (D ≤ 116/1000 ∧ 65515/10000 - 386/100*L - 12*D ≤ E) ∨
         (D ≤ 159/1000 ∧ 64340/10000 - 402/100*L - 8*D ≤ E))
    (hr : 4*R ≤ 5158/1000 - 402/100*L) :
    4*R + 15/10000 ≤ E := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith only [hL,hr,h₁,h₂]


section UnitPaths

/-- Scalar form tested on the finite graph of ordered words. Each vertex
represents a unit quaternion, including the auxiliary paths. -/
def PathStress {ι ε : Type*} [Fintype ι] [Fintype ε] (a b : ε → ι)
    (w : ε → ℝ) (t : Cell 4 → ι) (d : ι → ℝ) (rate : ℝ) : Prop :=
  ∀ x : ι → ℝ, ∑ i, d i * (x i)^2 ≤
    (∑ e, w e * (x (a e) - x (b e))^2) + rate * ((1/16:ℝ) * ∑ u, x (t u))^2

/-- Lift the scalar certificate by Parseval. The vertices need not lie
in a common circle, and the proof uses the individual unit norms. -/
theorem unit_path_stress {ι ε : Type*} [Fintype ι] [Fintype ε] {a b : ε → ι}
    {w : ε → ℝ} {t : Cell 4 → ι} {d : ι → ℝ} {rate : ℝ}
    (h : PathStress a b w t d rate) {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (v : ι → SU2) (ht : ∀ u, v (t u) = path U l u) :
    ∑ i, d i ≤
      (∑ e, w e * ‖quaternion (v (a e)) - quaternion (v (b e))‖^2) +
      rate * ‖mean U l‖^2 := by
  let B := stdOrthonormalBasis ℝ (Quaternion ℝ)
  have ps (x : Quaternion ℝ) :
      ∑ j, ⟪B j, x⟫_ℝ^2 = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using B.sum_sq_norm_inner_right x
  have hc := sum_le_sum (s := univ) (fun j _ =>
    h (fun i => ⟪B j, quaternion (v i)⟫_ℝ))
  have hm (j) : (1/16:ℝ) * ∑ u, ⟪B j, quaternion (v (t u))⟫_ℝ =
      ⟪B j, mean U l⟫_ℝ := by
    simp only [mean, ht, real_inner_smul_right, inner_sum]
  simp only [hm, ← inner_sub_right, sum_add_distrib] at hc
  rw [sum_comm, sum_comm (f := fun j e =>
    w e * ⟪B j, quaternion (v (a e)) - quaternion (v (b e))⟫_ℝ^2)] at hc
  simpa only [← mul_sum, ps, norm_quaternion, one_pow, mul_one] using hc

/-- An energy below the two staggered trial thresholds excludes even a
nearly collapsed mean, without an assumption about the kernel direction. -/
theorem unit_path_floor {ι ε : Type*} [Fintype ι] [Fintype ε] {a b : ε → ι}
    {w : ε → ℝ} {t : Cell 4 → ι} {d : ι → ℝ}
    (h : PathStress a b w t d 20) (hd : 2*(402/100:ℝ) < ∑ i, d i)
    {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (v : ι → SU2) (ht : ∀ u, v (t u) = path U l u) {S : ℝ}
    (hs : (∑ e, w e * ‖quaternion (v (a e)) - quaternion (v (b e))‖^2) ≤ 2*S) :
    402/100 < S + 10 * ‖mean U l‖^2 ∧
    (S ≤ 37644/10000 → 159/1000 < ‖mean U l‖) ∧
    (S ≤ 366091/100000 → 189/1000 < ‖mean U l‖) := by
  have ht' := unit_path_stress h U l v ht
  have hx : 402/100 < S + 10 * ‖mean U l‖^2 := by linarith only [ht', hd, hs]
  refine ⟨hx, ?_, ?_⟩ <;> intro he <;> by_contra! hsmall <;>
    nlinarith only [hx, he, hsmall, norm_nonneg (mean U l)]

end UnitPaths


section SplitPaths

/-- Left multiplication by a unit quaternion preserves the real pairing. -/
lemma split_inner (P : SU2) (F B : ℍ) :
    ⟪quaternion P * F, quaternion P * B⟫_ℝ = ⟪F,B⟫_ℝ :=
  (quaternionLeft P).inner_map_map _ _

lemma split_one (P : SU2) (F A B : ℍ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c^2 * ‖F‖^2 - 2*c*(⟪quaternion P * F,A⟫_ℝ + ⟪F,B⟫_ℝ)
        + (‖A‖^2 + 2*⟪A,quaternion P * B⟫_ℝ + ‖B‖^2) := by
  have hh := sq_nonneg ‖c • (quaternion P * F) - (A+quaternion P * B)‖
  rw [norm_sub_sq_real, norm_smul, norm_add_sq_real, Real.norm_eq_abs, abs_of_nonneg hc,
    real_inner_smul_left,inner_add_right,split_inner,norm_mul,norm_mul,norm_quaternion,
    one_mul,one_mul,mul_pow] at hh
  linarith only [hh]

lemma split_cross (M A B : ℍ) :
    2*⟪A,M*B⟫_ℝ ≤ ‖M‖*(‖A‖^2+‖B‖^2) := by
  have hi := real_inner_le_norm A (M*B)
  rw [norm_mul] at hi
  nlinarith only [hi,mul_nonneg (norm_nonneg M) (sq_nonneg (‖A‖-‖B‖))]

/-- Joint estimate on both halves of all translated paths. The right
factor F may itself be a signed sum of quaternion transports. -/
theorem split_paths {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (F : Cell 4 → ℍ) :
    ‖(1/16:ℝ) • ∑ x, quaternion (path U l x) * F x‖^2 +
    ‖(1/16:ℝ) • ∑ x, F x‖^2 ≤
    (1+‖mean U l‖) * ((1/16:ℝ) * ∑ x, ‖F x‖^2) := by
  let A := (1/16:ℝ) • ∑ x, quaternion (path U l x) * F x
  let B := (1/16:ℝ) • ∑ x, F x
  let c := 1+‖mean U l‖
  have hc : 0 < c := by unfold c; positivity
  have h := sum_nonneg (s:=univ) (fun x _ => split_one (path U l x) (F x) A B hc.le)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, ← inner_sum,
    ← sum_mul, sum_const, card_univ,nsmul_eq_mul] at h
  have hn : Fintype.card (Cell 4) = 16 := by simp [Cell]
  have h₁ : (∑ x, quaternion (path U l x) * F x) = (16:ℝ) • A := by
    unfold A
    rw [smul_smul,show (16:ℝ)*(1/16) = 1 by norm_num,one_smul]
  have h₂ : (∑ x, F x) = (16:ℝ) • B := by
    unfold B
    rw [smul_smul,show (16:ℝ)*(1/16) = 1 by norm_num,one_smul]
  have h₃ : (∑ x, quaternion (path U l x)) = (16:ℝ) • mean U l := by
    unfold mean
    rw [smul_smul,show (16:ℝ)*(1/16) = 1 by norm_num,one_smul]
  rw [hn,h₁,h₂,h₃,smul_mul_assoc,real_inner_smul_left A A (16:ℝ),real_inner_smul_left B B (16:ℝ),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_smul_right] at h
  push_cast at h
  have hh : ‖A‖^2 + ‖B‖^2 ≤ c * ((1/16:ℝ) * ∑ x, ‖F x‖^2) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    unfold c at h ⊢
    linarith only [h,split_cross (mean U l) A B]
  exact hh



def splitCost (F : Cell 4 → ℍ) : ℝ := (1/16:ℝ) * ∑ x, ‖F x‖^2

def splitExcess {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (F : Cell 4 → ℍ) : ℝ :=
  ‖(1/16:ℝ) • ∑ x, quaternion (path U l x) * F x‖^2 +
    ‖(1/16:ℝ) • ∑ x, F x‖^2 - splitCost F

/-- Two finite checks suffice: the total cost of the split rows and a
lower bound on the residual after charging each fine square at most once. -/
theorem split_energy {ι : Type*} [Fintype ι] {n : ℕ} (U : Field (doubleIndex n))
    (l : Link 4 n) (F : ι → Cell 4 → ℍ) {S : ℝ}
    (hc : ∑ j, splitCost (F j) ≤ 67/10)
    (h : 5363/1000 ≤ S + 8*‖mean U l‖^2 + ∑ j, splitExcess U l (F j)) :
    5363/1000 ≤ S + 8*‖mean U l‖^2 + 67/10*‖mean U l‖ := by
  have hh (j : ι) : splitExcess U l (F j) ≤ splitCost (F j)*‖mean U l‖ := by
    unfold splitExcess splitCost
    linarith only [split_paths U l (F j)]
  have he := sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [← sum_mul] at he
  exact h.trans (add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))))

theorem split_clearance {r S : ℝ} (hr : 0 ≤ r)
    (h : 5363/1000 ≤ S + 8*r^2 + 67/10*r) :
    (S ≤ 516/100 → 288/10000 < r) ∧
    (S ≤ 377/100 → 193/1000 < r) ∧
    (S ≤ 366091/100000 → 203/1000 < r) := by
  refine ⟨?_,?_,?_⟩ <;> intro he <;> by_contra! hsmall <;>
    nlinarith only [h,he,hsmall,hr,mul_le_mul_of_nonneg_left hsmall hr]

/-- At the four-face energy budget, even a cone about the opposite
direction is excluded. The zero-length case needs no polar choice. -/
theorem split_misalignment {r S m : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : 536/100 ≤ S + 8*r^2 + 67/10*r) (hu : 402/100 ≤ S + 10*r^2)
    (hd : 1-r^2 ≤ 58/100*S) (he : S+4*m ≤ 516/100) :
    m < 191/100*r := by
  by_contra! hv
  rcases le_total r (21/100) with h₁|h₁
  · nlinarith only [h,hv,he,hr,mul_le_mul_of_nonneg_left h₁ hr]
  rcases le_total r (55/100) with h₂|h₂
  · nlinarith only [hu,hv,he,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · nlinarith only [hd,hv,he,h₂,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hr')]

end SplitPaths


section LocalFace

open StrongCouplingCrossing

private theorem quaternion_unit (q : ℍ) (h : ‖q‖ = 1) : ∃ U : SU2, quaternion U = q := by
  let z : Metric.sphere (0:ℍ) 1 := ⟨q,by simpa using h⟩
  exact ⟨sphereHomeomorph.symm z, congrArg Subtype.val (sphereHomeomorph.apply_symm_apply z)⟩

private lemma arc_symm (x y : SU2) : arc x y = arc y x := by
  rw [arc_inner, arc_inner, InnerProductGeometry.angle_comm]

lemma arc_midpoint (x y : SU2) (h : arc x y < π) :
    ∃ z, arc x z = arc x y / 2 ∧ arc z y = arc x y / 2 := by
  let t := arc x y / 2
  have ht : 0 ≤ t := by unfold t; linarith [(arc_mem x y).1]
  have hl : t < π / 2 := by unfold t; linarith
  have hc := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hl⟩)
  have he : ⟪quaternion x,quaternion y⟫_ℝ = 2*cos t ^ 2 - 1 := by
    change pairing x (quaternion y) = _
    rw [← arc_cos,← cos_two_mul,show 2*t = arc x y by unfold t; ring]
  have hn : ‖quaternion x+quaternion y‖ = 2*cos t := by
    have hu := norm_add_sq_real (quaternion x) (quaternion y)
    rw [he,norm_quaternion,norm_quaternion] at hu
    nlinarith only [hu,hc,norm_nonneg (quaternion x + quaternion y)]
  obtain ⟨z,hz⟩ := quaternion_unit ((2*cos t)⁻¹ • (quaternion x+quaternion y)) (by
    rw [norm_smul,hn,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)])
  have ht' : arccos (cos t) = t := arccos_cos ht (by linarith [pi_pos])
  refine ⟨z,?_,?_⟩
  · change arccos _ = t
    rw [← ht']
    apply congrArg arccos
    rw [pairing,hz,real_inner_smul_right,inner_add_right,
        real_inner_self_eq_norm_sq,norm_quaternion,he]
    field_simp
    ring
  · rw [arc_symm]
    change arccos _ = t
    rw [← ht']
    apply congrArg arccos
    rw [pairing,hz,real_inner_smul_right,inner_add_right,
        real_inner_self_eq_norm_sq,norm_quaternion,real_inner_comm (quaternion x),he]
    field_simp
    ring

private lemma arc_turn (u v x y : SU2) :
    arc (u⁻¹*v) (u⁻¹*(x*y⁻¹)*v) = arc x y := by
  calc
    _ = arc (x*y⁻¹) 1 := by
      rw [arc_symm]
      simpa only [inv_inv,mul_one] using arc_frame u⁻¹ v⁻¹ (x*y⁻¹) 1
    _ = arc x y := by simpa using arc_frame 1 y x y

/-- Turn the ordered loop to any target at distance less than π,
dividing the rotation equally between all four links. -/
theorem turn_holonomy (v : Fin 4 → SU2) (z : SU2)
    (h : arc z (holonomy v) < π) :
    ∃ w, holonomy w = z ∧ ∀ i, arc (v i) (w i) = arc z (holonomy v) / 4 := by
  obtain ⟨m,hm,hm'⟩ := arc_midpoint z (holonomy v) h
  obtain ⟨l,hl,hl'⟩ := arc_midpoint z m (by linarith [pi_pos])
  obtain ⟨r,hr,hr'⟩ := arc_midpoint m (holonomy v) (by linarith [pi_pos])
  let a := v 0
  let b := a*v 1
  let c := b*(v 2)⁻¹
  let d := c*(v 3)⁻¹
  let w : Fin 4 → SU2 := ![1⁻¹*(z*l⁻¹)*a, a⁻¹*(l*m⁻¹)*b,
    c⁻¹*(r*m⁻¹)*b,d⁻¹*(d*r⁻¹)*c]
  refine ⟨w,?_,?_⟩
  · simp only [holonomy,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    group
  intro i
  have h₀ := arc_turn 1 a z l
  have h₁ := arc_turn a b l m
  have h₂ := arc_turn c b r m
  have h₃ := arc_turn d c d r
  rw [show (1:SU2)⁻¹*a = v 0 by simp [a]] at h₀
  rw [show a⁻¹*b = v 1 by simp [b]] at h₁
  rw [show c⁻¹*b = v 2 by simp [c,mul_assoc],arc_symm r m] at h₂
  rw [show d⁻¹*c = v 3 by simp [d,mul_assoc],arc_symm d r] at h₃
  change arc (v 3) (w 3) = arc r (holonomy v) at h₃
  fin_cases i
  · exact h₀.trans (by linarith only [hm,hl])
  · exact h₁.trans (by linarith only [hm,hl'])
  · exact h₂.trans (by linarith only [hm',hr])
  · exact h₃.trans (by linarith only [hm',hr'])

/-- Changing the target on one edge and reducing its kernel coefficient.
The norm of the mean can be zero. -/
theorem turn_penalty (v w : SU2) (M : ℍ) (hM : ‖M‖ ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    a*(‖M‖-pairing w M) ≤ b*(‖M‖-pairing v M) +
      (a*b/(2*(b-a))) * (arc v w)^2 := by
  let Z := b • quaternion v - a • quaternion w
  have hb : 0 < b := ha.trans_lt hab
  have he : ‖Z‖^2 ≤ (b-a)^2+a*b*(arc v w)^2 := by
    unfold Z
    rw [norm_sub_sq_real, norm_smul,norm_smul,norm_quaternion,norm_quaternion,
      Real.norm_of_nonneg ha,Real.norm_of_nonneg hb.le,real_inner_smul_left,
      real_inner_smul_right]
    have ht := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=arc v w))
      (mul_nonneg ha hb.le)
    rw [arc_cos,pairing] at ht
    linarith only [ht]
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hu : ‖Z‖ ≤ (b-a)+a*b/(2*(b-a))*(arc v w)^2 := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [he,sq_nonneg (‖Z‖-(b-a))]
  have hh := (real_inner_le_norm Z M).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg M))
  have hs := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ a*b/(2*(b-a))*(arc v w)^2 by positivity)
  unfold Z at hh
  rw [inner_sub_left,real_inner_smul_left, real_inner_smul_left] at hh
  unfold pairing
  linarith only [hh,hs]

def localPenalty (M : Fin 4 → ℍ) (v : Fin 4 → SU2) : ℝ :=
  ∑ i, (‖M i‖ - pairing (v i) (M i))

/-- The two types of finite stress certificate. The single-edge rows
test for a short mean in a two-cell box. The remaining rows use a
secant on each of the four intervals for the squared lengths. -/
theorem local_stress (M : Fin 4 → ℍ) (w : Fin 4 → SU2)
    (r u p : Fin 4 → ℝ) {S : ℝ} (hM : ∀ i, ‖M i‖ ≤ 1)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) (215/100))
    (hedge : ∀ i, 174/100 ≤ S + u i * (‖M i‖^2 - r i ^ 2))
    (hface : 174/100 ≤ S + ∑ i, p i *
       ((‖M i‖^2+r i)/(1+r i) - pairing (w i) (M i))) :
    174/100 ≤ S + 215/100 * localPenalty M w := by
  have hn (i) : 0 ≤ ‖M i‖-pairing (w i) (M i) :=
    sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le _ _))
  by_cases hs : 174/100 ≤ S
  · exact hs.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg (fun i _ => hn i))))
  apply hface.trans
  unfold localPenalty
  rw [mul_sum]
  apply add_le_add le_rfl
  refine sum_le_sum (fun i _ => ?_)
  have hlow : r i ≤ ‖M i‖ := by
    by_contra! h
    have hc := mul_nonpos_of_nonneg_of_nonpos (hu i)
      (show ‖M i‖^2-r i^2 ≤ 0 by nlinarith only [h, norm_nonneg (M i)])
    linarith only [hs,hc,hedge i]
  have hsec : (‖M i‖^2+r i)/(1+r i) ≤ ‖M i‖ := by
    rw [div_le_iff₀ (by linarith only [hr i])]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr (hM i))]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hsec le_rfl) (hp i).1).trans
    (mul_le_mul_of_nonneg_right (hp i).2 (hn i))

/-- The noncommutative four-link estimate. A certificate at a single target
gives a lower bound for every loop of positive angle. -/
theorem turn_sector (M : Fin 4 → ℍ) (v : Fin 4 → SU2)
    (hM : ∀ i, ‖M i‖ ≤ 1) {S h a b : ℝ} (hS : 0 ≤ S)
    (ha : 0 < a) (hab : a < b) (hb : 4 ≤ b)
    (ht : 0 < arc (holonomy v) 1)
    (hc : ∀ w : Fin 4 → SU2, quaternion (holonomy w) = -1 →
      h ≤ S + a*localPenalty M w) :
    4*h/b-a/(2*(b-a))*(π-arc (holonomy v) 1)^2 ≤ S + 4*localPenalty M v := by
  obtain ⟨z,hz⟩ := quaternion_unit (-1) (by simp)
  have he : arc z (holonomy v) = π - arc (holonomy v) 1 := by
    rw [arc_symm,arc,arc,pairing,pairing,hz,quaternion_one,inner_neg_right,arccos_neg]
  obtain ⟨w,hw,hvw⟩ := turn_holonomy v z (by linarith only [he,ht])
  have hi (i : Fin 4) := turn_penalty (v i) (w i) (M i) (hM i) ha.le hab
  simp_rw [hvw,he] at hi
  have hh := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have hp := hc w (hw ▸ hz)
  have h1 : 0 < b := ha.trans hab
  unfold localPenalty at hp ⊢
  push_cast at hh
  rw [show a*b/(2*(b-a)) = a/(2*(b-a))*b by ring] at hh
  rw [sub_le_iff_le_add,div_le_iff₀ h1]
  linarith only [hp,hh,mul_le_mul_of_nonneg_right hb hS]

/-- Three disjoint local lower bounds pay all four changes. -/
theorem separated_four {E x y z u v w t : ℝ} (he : x+y+z ≤ E)
    (hx : u+44/100 ≤ x) (hy : v+44/100 ≤ y)
    (hz : w+44/100 ≤ z) (ht : t ≤ 129/100) :
    u+v+w+t+3/100 ≤ E := by
  linarith only [he,hx,hy,hz,ht]

end LocalFace


section BoxCertificate

/-- A cube with one charged face. If each of the five other faces
is available to several cubes, allocate its cost in equal shares.
The price of the first face uses the sum of those multiplicities. -/
theorem exterior_cube {ι : Type*} [Fintype ι] (y m : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, 0 < m i) {a : ℝ}
    (h : √a ≤ ∑ i, √(y i)) (ha : 0 ≤ a) :
    a ≤ (∑ i, m i) * ∑ i, y i / m i := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => √(m i))
    (fun i => √(y i) / √(m i))
  have he (i) : √(m i) * (√(y i) / √(m i)) = √(y i) :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hm i)).ne'
  simp only [he, div_pow, Real.sq_sqrt (hm _).le, Real.sq_sqrt (hy _)] at hh
  exact (Real.sq_sqrt ha).symm.le.trans
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (sum_nonneg (fun _ _ => Real.sqrt_nonneg _))).mpr h
      |>.trans hh)

/-- A sum of integer Gram rows on ordered quaternion words. The tag
on a word can contain both a path and its orientation. -/
theorem word_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → SU2) (c : ι → κ → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, c i j * c i k * pairing (x j) (quaternion (x k)) := by
  refine sum_nonneg (fun i _ => ?_)
  have h := sq_nonneg ‖∑ j, c i j • quaternion (x j)‖
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  rw [sum_comm] at h
  simpa only [pairing, mul_assoc, mul_comm, mul_left_comm] using h

/-- Rounding need not give a feasible dual solution. Each remaining
ordered trace is charged its absolute coefficient. -/
theorem word_remainder {ι : Type*} [Fintype ι]
    (x : ι → SU2) (c : ι → ℝ) {a s g : ℝ} (hg : 0 ≤ g)
    (he : s = a + g + ∑ i, c i * pairing (x i) (quaternion 1)) :
    a - ∑ i, |c i| ≤ s := by
  have h := sum_le_sum (s := univ) (fun i _ => show
      -|c i| ≤ c i * pairing (x i) (quaternion 1) from by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_pairing_le _ _) (abs_nonneg _)).trans
      (by rw [norm_quaternion, mul_one]))
  rw [sum_neg_distrib] at h
  linarith only [he,hg,h]

/-- The lower endpoint or upper endpoint suffices even if the
multiplier of the squared length has either sign. -/
theorem price_endpoints {p q l u t : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (ht : t ∈ Set.Icc l u) :
    min (p*l-q*l^2) (p*u-q*u^2) ≤ p*t-q*t^2 := by
  by_cases h : q*(t+l) ≤ p
  · exact (min_le_left _ _).trans (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h)])
  have hq : 0 ≤ q := by
    by_contra! hq
    have := mul_nonpos_of_nonpos_of_nonneg hq.le (add_nonneg (hl.trans ht.1) hl)
    exact h (this.trans hp)
  have he : p ≤ q*(t+u) := (not_le.mp h).le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht.1,ht.2]) hq)
  exact (min_le_right _ _).trans (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr he)])

/-- Assemble a finite box of norm intervals, after root gauge
fixing. The middle directions occur only in the signed linear terms.
A row may reduce each penalty to a separate nonnegative price. -/
theorem stress_box {ι : Type*} [Fintype ι] (M : ι → ℍ) (w : ι → SU2)
    (l u p q b : ι → ℝ) {S K : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hp : ∀ i, p i ∈ Set.Icc 0 (b i))
    (hr : ∀ i, ‖M i‖ ∈ Set.Icc (l i) (u i))
    (hs : K ≤ S + ∑ i, (q i * ‖M i‖^2 - p i * pairing (w i) (M i))) :
    K + (∑ i, min (p i*l i-q i*l i^2) (p i*u i-q i*u i^2)) ≤
      S + ∑ i, b i * (‖M i‖ - pairing (w i) (M i)) := by
  refine (add_le_add_left hs _).trans ?_
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum (fun i _ => ?_))
  have hd := (le_abs_self _).trans (abs_pairing_le (w i) (M i))
  have he := price_endpoints (q := q i) (hp i).1 (hl i) (hr i)
  linarith only [he,mul_le_mul_of_nonneg_right (hp i).2 (sub_nonneg.mpr hd)]

/-- Clearance at the original staggered threshold, before using
the lower cost of the one-versus-three trial. -/
theorem antipodal_clearance {a P : ℝ} (ha : 37644/10000 ≤ a)
    (hp : P ≤ 259281/100000) :
    4 - 2*√2 + 1/100000 < a - P := by
  have hl : (141421/100000:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith only [hl,ha,hp]

open StrongCouplingCrossing in
/-- Combine the split-path and signed word checks on the actual four ordered
means. The two finite inputs are evaluated in the connector gauge with
the antipodal middle word reduced to three identities and a minus sign.
The letter identities and coverage of the boxes are checked separately. -/
theorem antipodal_energy {n : ℕ} (a : Plaquette 4 n)
    (U : Field (doubleIndex n)) (v : Fin 4 → SU2)
    (hedge : ∀ i, 5363/1000 ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
      8*‖mean U (linkAt a i)‖^2 + 67/10*‖mean U (linkAt a i)‖)
    (hbox : (∀ i, ‖mean U (linkAt a i)‖ ∈ Set.Icc (193/1000:ℝ) 1) →
      ∃ (l u p q : Fin 4 → ℝ) (K : ℝ),
        (∀ i, 0 ≤ l i) ∧ (∀ i, p i ∈ Set.Icc (0:ℝ) 4) ∧
        (∀ i, ‖mean U (linkAt a i)‖ ∈ Set.Icc (l i) (u i)) ∧
        K ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
          ∑ i, (q i * ‖mean U (linkAt a i)‖^2 - p i * pairing (v i)
            (mean U (linkAt a i))) ∧
        377/100 ≤ K + ∑ i, min (p i*l i-q i*l i^2) (p i*u i-q i*u i^2)) :
    377/100 ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
      4*localPenalty (fun i => mean U (linkAt a i)) v := by
  by_cases h : 377/100 ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg (fun _ _ => sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le _ _))))))
  obtain ⟨l,u,p,q,K,hl,hp,hr,hs,hk⟩ := hbox (fun i =>
    ⟨((split_clearance (norm_nonneg _) (hedge i)).2.1 (le_of_not_ge h)).le,norm_mean_le _ _⟩)
  unfold localPenalty
  rw [mul_sum]
  exact hk.trans (stress_box (fun i => mean U (linkAt a i)) v l u p q
    (fun _ => 4) hl hp hr hs)

/-- Evaluating the fourth-degree truncation at two after reverting
the cosine. The input coefficients multiply the even powers of the angle. -/
theorem price_at_two {a b c d : ℝ} (ha : a ≤ 1/(2*(123482/100000)))
    (hb : b ≤ -1198/1000000) (hc : c ≤ 35/10000000) (hd : d ≤ 25/10000000) :
    a*(4+4/3+32/45+16/35) + b*(16+32/3+16*(1/9+16/45)) + c*128 + d*256 <
      259281/100000 := by
  linarith only [ha,hb,hc,hd]

/-- The solved-link angular loss still leaves a strict reserve throughout
an interval ending at the antipode. -/
theorem antipodal_arc_reserve {t a P : ℝ} (ht : π - 1/1000 ≤ t)
    (ha : 377/100 - 4*(π-t) ≤ a) (hp : P ≤ 259281/100000) :
    4 - 2*√2 + 1/1000 < a - P := by
  have hl : (141421/100000:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith only [hl,ha,hp,ht]

end BoxCertificate


section Adjacent

/-- Turn three consecutive links to a given product. The fourth link,
which may also belong to a second marked face, is held fixed. -/
theorem turn_three (v : Fin 3 → SU2) (z : SU2)
    (h : arc z (v 0*v 1*v 2) < π) :
    ∃ w : Fin 3 → SU2, w 0*w 1*w 2 = z ∧
       ∑ i, arc (v i) (w i) ^ 2 = 3/8 * arc z (v 0*v 1*v 2)^2 := by
  let a := v 0
  let b := a*v 1
  let c := b*v 2
  obtain ⟨m,hm,hm'⟩ := arc_midpoint z c h
  obtain ⟨r,hr,hr'⟩ := arc_midpoint m c (by linarith only [hm',h,pi_pos])
  let w : Fin 3 → SU2 := ![1⁻¹*(z*m⁻¹)*a, a⁻¹*(m*r⁻¹)*b,b⁻¹*(r*c⁻¹)*c]
  refine ⟨w,?_,?_⟩
  · simp only [w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    group
  have h₀ := arc_turn 1 a z m
  have h₁ := arc_turn a b m r
  have h₂ := arc_turn b c r c
  rw [show (1:SU2)⁻¹*a = v 0 by simp [a]] at h₀
  rw [show a⁻¹*b = v 1 by simp [b]] at h₁
  rw [show b⁻¹*c = v 2 by simp [c]] at h₂
  change arc (v 0) (w 0) = _ at h₀
  change arc (v 1) (w 1) = _ at h₁
  change arc (v 2) (w 2) = _ at h₂
  rw [Fin.sum_univ_three,h₀,h₁,h₂,hm,hr,hr',hm']
  change _ = 3/8 * arc z c ^ 2
  ring

/-- If two adjacent links are shared with other faces, distribute the
angular error evenly over the two remaining links. -/
theorem turn_two (v : Fin 2 → SU2) (z : SU2)
    (h : arc z (v 0*v 1) < π) :
    ∃ w : Fin 2 → SU2, w 0*w 1 = z ∧
       ∑ i, arc (v i) (w i) ^ 2 = 1/2 * arc z (v 0*v 1)^2 := by
  let a := v 0
  let b := a*v 1
  obtain ⟨m,hm,hm'⟩ := arc_midpoint z b h
  let w : Fin 2 → SU2 := ![1⁻¹*(z*m⁻¹)*a, a⁻¹*(m*b⁻¹)*b]
  refine ⟨w,?_,?_⟩
  · simp only [w,Matrix.cons_val_zero,Matrix.cons_val_one]
    group
  have h₀ := arc_turn 1 a z m
  have h₁ := arc_turn a b m b
  rw [show (1:SU2)⁻¹*a = v 0 by simp [a]] at h₀
  rw [show a⁻¹*b = v 1 by simp [b]] at h₁
  change arc (v 0) (w 0) = _ at h₀
  change arc (v 1) (w 1) = _ at h₁
  rw [Fin.sum_univ_two,h₀,h₁,hm,hm']
  change _ = 1/2 * arc z b ^ 2
  ring

/-- Kernel cost on the private edges of a face, written in the order
of traversal with the attached means in the same orientation. -/
def privatePenalty {d : ℕ} (M : Fin d → ℍ) (v : Fin d → SU2) : ℝ :=
  ∑ i, (‖M i‖ - pairing (v i) (M i))

/-- Simultaneous turns on disjoint private edges. The constant S can
include shared kernel costs as well as fine plaquette energies. In
particular, the joint test on the turned configuration pays S once. -/
theorem simultaneous_turn {ι : Type*} [Fintype ι] {d : ℕ}
    (prod : (Fin d → SU2) → SU2) (M : ι → Fin d → ℍ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (v : ι → Fin d → SU2) (z : ι → SU2)
    {a c S H : ℝ} (ha : 0 ≤ a) (ha' : a < 4)
    (turn : ∀ i, ∃ w : Fin d → SU2, prod w = z i ∧
      ∑ j, arc (v i j) (w j) ^ 2 = c * arc (z i) (prod (v i))^2)
    (joint : ∀ w : ι → Fin d → SU2, (∀ i, prod (w i) = z i) →
      H ≤ S + a * ∑ i, privatePenalty (M i) (w i)) :
    H ≤ S + 4 * ∑ i, privatePenalty (M i) (v i) +
      (a*4/(2*(4-a)) * c) * ∑ i, arc (z i) (prod (v i))^2 := by
  choose w hw ht using turn
  have h (i : ι) : a * privatePenalty (M i) (w i) ≤
      4 * privatePenalty (M i) (v i) +
        a*4/(2*(4-a)) * c * arc (z i) (prod (v i))^2 := by
    have hs := sum_le_sum (s := univ) (fun j _ =>
      turn_penalty (v i j) (w i j) (M i j) (hM i j) ha ha')
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ht i,← mul_assoc] at hs
    exact hs
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  linarith only [hs,joint w hw]

/-- Joint turn of the three faces corresponding to the sides of
a triangle on three coordinate rays. Each private path has length two. -/
theorem triangle_turn (M : Fin 3 → Fin 2 → ℍ) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (v : Fin 3 → Fin 2 → SU2) (z : Fin 3 → SU2)
    (h : ∀ i, arc (z i) (v i 0 * v i 1) < π) {S : ℝ}
    (joint : ∀ w : Fin 3 → Fin 2 → SU2, (∀ i, w i 0 * w i 1 = z i) →
      4716/1000 ≤ S + 348/100 * ∑ i, privatePenalty (M i) (w i)) :
    4716/1000 ≤ S + 4 * ∑ i, privatePenalty (M i) (v i) +
      87/13 * ∑ i, arc (z i) (v i 0 * v i 1)^2 := by
  have hh := simultaneous_turn (fun u => u 0*u 1) M hM v z
    (by norm_num : (0:ℝ) ≤ 348/100) (by norm_num)
    (c:=1/2) (fun i => turn_two _ _ (h i)) joint
  norm_num at hh ⊢
  exact hh

/-- Joint turn of three or four faces through the same edge.
The coefficient varies with the price on the three private links. -/
theorem star_turn {n : ℕ} (M : Fin n → Fin 3 → ℍ) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (v : Fin n → Fin 3 → SU2) (z : Fin n → SU2)
    (h : ∀ i, arc (z i) (v i 0 * v i 1 * v i 2) < π) {S H a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 4)
    (joint : ∀ w : Fin n → Fin 3 → SU2, (∀ i, w i 0 * w i 1 * w i 2 = z i) →
      H ≤ S + a * ∑ i, privatePenalty (M i) (w i)) :
    H ≤ S + 4 * ∑ i, privatePenalty (M i) (v i) +
      (3*a/(4*(4-a))) * ∑ i, arc (z i) (v i 0 * v i 1 * v i 2)^2 := by
  have hh := simultaneous_turn (fun u => u 0*u 1*u 2) M hM v z ha ha'
    (c:=3/8) (fun i => turn_three _ _ (h i)) joint
  rw [show 3*a/(4*(4-a)) = a*4/(2*(4-a)) * (3/8) by field_simp [sub_ne_zero.mpr ha'.ne']; ring]
  exact hh

/-- If the largest change has a loop angle above 2.93, then a
second change at angle at most 2.93 leaves a positive reserve. -/
theorem second_angle {a b c d P E : ℝ}
    (hc : c ≤ b) (hd : d ≤ b) (h : b ≤ 845/1000)
    (hp : 254/100 ≤ P) (he : a+P ≤ E) :
    a+b+c+d+5/1000 ≤ E := by
  linarith only [hc,hd,h,hp,he]

/-- A two-face antipodal test suffices to cover all four changes
when the two largest ones have high loop angles. -/
theorem two_largest {a b c d x y E : ℝ}
    (ha : b ≤ a) (hc : c ≤ b) (hd : d ≤ b)
    (hx : x ∈ Set.Icc (0:ℝ) (212/1000)) (hy : y ∈ Set.Icc (0:ℝ) (212/1000))
    (h₁ : 4*a+402/100*x ≤ 5158/1000) (h₂ : 4*b+402/100*y ≤ 5158/1000)
    (he : 516/100 ≤ E + 37/4 * (x^2+y^2)) :
    a+b+c+d+2/1000 ≤ E := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (212/1000)) :
      37/4*t^2 ≤ 201/100*t := by
    nlinarith only [ht.1,mul_le_mul_of_nonneg_left ht.2 ht.1]
  linarith only [ha,hc,hd,h₁,h₂,he,h x hx,h y hy]

end Adjacent


section Vertex
open StrongCouplingCrossing

/-- Each coordinate of a vertex lies in a singleton or on one specified
unit edge. These are precisely the four corners, including modular wrap. -/
def IsVertex {d n : ℕ} (p : Plaquette d n) (x : Site d n) : Prop :=
  ∀ j, x j = p.1 j ∨ (j = p.2.val.1 ∨ j = p.2.val.2) ∧ x j = p.1 j + 1

private lemma unit_choice {m : ℕ} (hm : 3 < m) {a b c u v t : ZMod m}
    (hu : u = a + 1) (hv : v = a)
    (ht : t ≠ a) (ht' : t ≠ a + 1)
    (hb : u = b ∨ u = b + 1) (hb' : t = b ∨ t = b + 1)
    (hc : v = c ∨ v = c + 1) (hc' : t = c ∨ t = c + 1) : False := by
  have hb₀ : b = a + 1 := by
    rcases hb with hb|hb
    · exact hb.symm.trans hu
    have e : b = a := add_right_cancel (hb.symm.trans hu)
    rcases hb' with h|h
    · exact (ht (h.trans e)).elim
    · exact (ht' (by rw [h,e])).elim
  have hc₀ : c + 1 = a := by
    rcases hc with h|h
    · have e := h.symm.trans hv
      rcases hc' with h|h
      · exact (ht (h.trans e)).elim
      · exact (ht' (by rw [h,e])).elim
    exact h.symm.trans hv
  have h₁ : t = a + 1 + 1 :=
    (hb'.resolve_left (fun h => ht' (h.trans hb₀))).trans (by rw [hb₀])
  have h₂ : t = c := hc'.resolve_right (fun h => ht (h.trans hc₀))
  have h₃ : ((3:ℕ) : ZMod m) = 0 := by
    rw [h₂] at h₁
    rw [h₁] at hc₀
    apply add_left_cancel (a := a)
    push_cast
    linear_combination hc₀
  have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 m).mp h₃)
  omega

/-- On sides greater than three, pairwise intersections of elementary
plaquettes force a common site. The family may have arbitrary size. -/
theorem common_vertex {d n : ℕ} (hn : 0 < n) (F : Finset (Plaquette d n))
    (h : ∀ p ∈ F, ∀ q ∈ F, ∃ x, IsVertex p x ∧ IsVertex q x) :
    ∃ x, ∀ p ∈ F, IsVertex p x := by
  classical
  by_cases ne : F.Nonempty
  · obtain ⟨p,hp⟩ := ne
    let C (q : Plaquette d n) (j : Fin d) (x : ZMod (n+3)) :=
      x = q.1 j ∨ (j = q.2.val.1 ∨ j = q.2.val.2) ∧ x = q.1 j + 1
    have one (j : Fin d) : ∃ t, ∀ q ∈ F, C q j t := by
      by_cases h₁ : ∀ q ∈ F, C q j (p.1 j)
      · exact ⟨_,h₁⟩
      push Not at h₁
      obtain ⟨q,hq,h₁⟩ := h₁
      refine ⟨p.1 j+1, fun r hr => ?_⟩
      by_contra h₂
      obtain ⟨x,hx,hx'⟩ := h p hp q hq
      obtain ⟨y,hy,hy'⟩ := h p hp r hr
      obtain ⟨z,hz,hz'⟩ := h q hq r hr
      have ex : x j = p.1 j+1 :=
        ((hx j).resolve_left (fun e => h₁ (e ▸ hx' j))).2
      have ey : y j = p.1 j :=
        (hy j).resolve_right (fun e => h₂ (e.2 ▸ hy' j))
      exact unit_choice (by omega : 3 < n+3)
        ex ey
        (fun e => h₁ (e ▸ hz j)) (fun e => h₂ (e ▸ hz' j))
        ((hx' j).imp_right And.right) ((hz j).imp_right And.right)
        ((hy' j).imp_right And.right) ((hz' j).imp_right And.right)
    choose x hx using one
    exact ⟨x, fun q hq j => hx j q hq⟩
  exact ⟨0,fun _ hp => (ne ⟨_,hp⟩).elim⟩

end Vertex


section Localization
open StrongCouplingCrossing

/-- For an angle above 2.62 the scalar trial grid supplies a price b
from the three choices 4, 4.35 and 4.85. Only a fixed four-cell action
is used. The lower bound at the antipode is a finite word test. -/
theorem cell_reserve {S Y b : ℝ} (hS : 0 ≤ S) (M : Fin 4 → ℍ) (v : Fin 4 → SU2)
    (hM : ∀ i, ‖M i‖ ≤ 1) (hv : 262/100 ≤ arc (holonomy v) 1)
    (hs : ∀ u : Fin 4 → SU2, quaternion (holonomy u) = -1 →
      265/100 ≤ S + 379/100 * localPenalty M u)
    (hb : 4 ≤ b)
    (h : Y + 1295/1000 ≤
      4*(265/100)/b - (379/100)/(2*(b-379/100)) * (π-arc (holonomy v) 1)^2) :
    Y + 1295/1000 ≤ S + 4*localPenalty M v :=
  h.trans (turn_sector M v hM hS (by norm_num) (by linarith only [hb]) hb
    (by linarith only [hv]) hs)

/-- Each of two disjoint cell groups pays its own change and another
entire face. -/
theorem detached_pair {L K a b c d : ℝ}
    (hl : a+1295/1000 ≤ L) (hk : b+1295/1000 ≤ K)
    (hc : c ≤ 12895/10000) (hd : d ≤ 12895/10000) :
    a+b+c+d+11/1000 ≤ L+K := by
  linarith only [hl,hk,hc,hd]

/-- At small reserve the third largest change exceeds the trial ceiling
below 2.79. If the fourth is below the ceiling at 2.62 then the third
already exceeds the trial ceiling below 2.93. -/
theorem third_face {a b c d P E : ℝ}
    (hb : b ≤ 12895/10000) (hd : d ≤ c) (hp : 254/100 ≤ P)
    (he : a+P ≤ E) (h : E < a+b+c+d+2/1000) :
    62/100 < c ∧ (d ≤ 403/1000 → 845/1000 < c) := by
  constructor
  · linarith only [hb,hd,hp,he,h]
  · intro hd'
    linarith only [hb,hd',hp,he,h]

/-- At a small reserve all high faces in the four-mark test meet at
one site. The bound for separated cells is needed only for distinct
members of the high family. -/
theorem high_vertex {d n : ℕ} (hn : 0 < n) (F : Finset (Plaquette d n))
    {E Y : ℝ} (he : E < Y+2/1000)
    (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      (¬∃ x, IsVertex p x ∧ IsVertex q x) → Y+2/1000 ≤ E) :
    ∃ x, ∀ p ∈ F, IsVertex p x := by
  apply common_vertex hn F
  intro p hp q hq
  by_cases e : p = q
  · subst q
    exact ⟨p.1,fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩
  by_contra h
  exact he.not_ge (hsep p hp q hq e h)

end Localization


section Incident
open StrongCouplingCrossing

/-- The fourth largest angle can pay part of the turning cost of the
third, even when only three faces have angles above 2.79. -/
theorem hub_turn_price {x a : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (352/1000))
    (ha : a+18/10*x ≤ 12895/10000) :
    a + 379/84 * x^2 ≤ 12895/10000 := by
  nlinarith only [ha,hx.1,mul_le_mul_of_nonneg_left hx.2 hx.1]

/-- At each of the two largest angles the individual change pays
the entire cost of turning that face. -/
theorem high_turn_price {x a : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (212/1000))
    (ha : a+201/100*x ≤ 12895/10000) :
    a + 379/42 * x^2 ≤ 12895/10000 := by
  nlinarith only [ha,hx.1,mul_le_mul_of_nonneg_left hx.2 hx.1]

/-- A short-link half-space disjoint from a high face cannot occur
at a competitive cost. The cost on the other side comes from the
four-cell certificate, applied after an equal turn of all four links. -/
theorem separate_short {S L E Y r : ℝ} (M : Fin 4 → ℍ) (v : Fin 4 → SU2)
    (hM : ∀ i, ‖M i‖ ≤ 1) (ht : 0 < arc (holonomy v) 1) (hS : 0 ≤ S)
    (hbox : ∀ u : Fin 4 → SU2, quaternion (holonomy u) = -1 →
      282/100 ≤ S + 379/100 * localPenalty M u)
    (hcut : r ≤ 45/100 → 243/100 ≤ L)
    (he : S + 4*localPenalty M v + L ≤ E)
    (hy : Y + 379/42 * (π-arc (holonomy v) 1)^2 ≤ 5158/1000)
    (h : E < Y + 2/1000) :
    45/100 < r := by
  by_contra! hle
  have hh := turn_sector M v hM hS (by norm_num : (0:ℝ)<379/100)
    (b:=4) (by norm_num) le_rfl ht hbox
  linarith only [hcut hle,he,hy,h,hh]

/-- Price two loops together after turning each product to the
antipode. No fine-energy term is duplicated in the joint test. -/
theorem joint_turn (M N : Fin 4 → ℍ) (v u : Fin 4 → SU2)
    (hM : ∀ i, ‖M i‖ ≤ 1) (hN : ∀ i, ‖N i‖ ≤ 1)
    {S h : ℝ} (hS : 0 ≤ S)
    (hv : 0 < arc (holonomy v) 1) (hu : 0 < arc (holonomy u) 1)
    (hc : ∀ w t : Fin 4 → SU2, quaternion (holonomy w) = -1 →
       quaternion (holonomy t) = -1 →
       h ≤ S + 379/100 * localPenalty M w + 379/100 * localPenalty N t) :
    h ≤ S + 4*localPenalty M v + 4*localPenalty N u +
      379/42*((π-arc (holonomy v) 1)^2+(π-arc (holonomy u) 1)^2) := by
  have ha := (by norm_num : (0:ℝ)<379/100)
  have hb := (by norm_num : (379/100:ℝ)<4)
  have ht (w : Fin 4 → SU2) (hw : quaternion (holonomy w) = -1) :=
    turn_sector N u hN
      (add_nonneg hS (mul_nonneg ha.le (show 0 ≤ localPenalty M w from
        sum_nonneg (fun _ _ => sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le _ _))))))
      ha hb le_rfl hu (hc w · hw)
  have hn : 0 ≤ localPenalty N u :=
    sum_nonneg (fun _ _ => sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le _ _)))
  have ht' := turn_sector M v hM (add_nonneg hS
    (mul_nonneg (by norm_num : (0:ℝ)≤4) hn)) ha hb le_rfl hv
    (h:=h-379/42*(π-arc (holonomy u) 1)^2)
    (fun w hw => by linarith only [ht w hw])
  linarith only [ht']

end Incident



/-- For four angles above 2.93, each change pays the loss in the
star calculation at price 3.7. -/
theorem four_star_reserve (x Y : Fin 4 → ℝ) {E : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) (212/1000))
    (hY : ∀ i, Y i + 201/100*x i ≤ 12895/10000)
    (ht : 516/100 ≤ E + 37/4 * ∑ i, x i ^ 2) :
    (∑ i, Y i) + 2/1000 ≤ E := by
  have hp (i : Fin 4) : Y i + 37/4*x i^2 ≤ 12895/10000 := by
    nlinarith only [hY i,(hx i).1,mul_le_mul_of_nonneg_left (hx i).2 (hx i).1]
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_add_distrib,← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  push_cast at hs
  linarith only [hs,ht]

/-- At three faces the same scalar test covers both the triangle
and the star. The fourth change can help pay the angular cost of
the third. -/
theorem three_face_reserve (x Y : Fin 3 → ℝ) {a E d : ℝ}
    (ha : a ≤ 361/52)
    (h₁ : Y 0 + 379/42 * x 0 ^ 2 ≤ 12895/10000)
    (h₂ : Y 1 + 379/42 * x 1 ^ 2 ≤ 12895/10000)
    (h₃ : Y 2 + d + 361/52 * x 2 ^ 2 ≤ 2135/1000)
    (ht : 4716/1000 ≤ E + a * ∑ i, x i ^ 2) :
    (∑ i, Y i) + d + 2/1000 ≤ E := by
  have hb := mul_le_mul_of_nonneg_right ha (sum_nonneg
    (s := (univ : Finset (Fin 3))) (fun i _ => sq_nonneg (x i)))
  rw [Fin.sum_univ_three] at ht hb ⊢
  linarith only [hb,h₁,h₂,h₃,ht,sq_nonneg (x 0),sq_nonneg (x 1)]

/-- A pair of edges with no common endpoint has two disjoint
half-space tests. Thus at a possible four-face competitor, short
lateral links can occur at only one end of the central edge. -/
theorem opposite_ends {r s S T E : ℝ}
    (hr : r ≤ 4/10 → 261/100 ≤ S) (hs : s ≤ 4/10 → 261/100 ≤ T)
    (he : S+T ≤ E) (h : E ≤ 516/100) :
    4/10 < r ∨ 4/10 < s := by
  by_contra! hle
  linarith only [hr hle.1, hs hle.2,he,h]



section Rays
variable {α : Type*} [DecidableEq α]

/-- At one common vertex encode a face by the two rays it uses.
If every two encodings meet, they have a common ray or they form
exactly the three sides of a triangle. -/
theorem star_or_triangle (F : Finset (Finset α)) (hne : F.Nonempty)
    (pairs : ∀ p ∈ F, p.card = 2)
    (meet : ∀ p ∈ F, ∀ q ∈ F, ∃ x ∈ p, x ∈ q) :
    (∃ x, ∀ p ∈ F, x ∈ p) ∨
    (∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      F = {{x,y},{x,z},{y,z}}) := by
  by_cases h : ∃ x, ∀ p ∈ F, x ∈ p
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (pairs p hp)
  have hits (x y : α) (hxy : ({x,y} : Finset α) ∈ F)
      (p : Finset α) (hp : p ∈ F) : x ∈ p ∨ y ∈ p := by
    obtain ⟨s,hs,hs'⟩ := meet _ hxy p hp
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl|rfl <;> simp [hs']
  have full (p : Finset α) (hp : p ∈ F) (x y : α) (hxy : x ≠ y)
      (hx : x ∈ p) (hy : y ∈ p) : p = {x,y} := by
    have hu : ({x,y} : Finset α) ⊆ p := by simp [Finset.insert_subset_iff,hx,hy]
    exact (eq_of_subset_of_card_le hu (by rw [pairs _ hp]; simp [hxy])).symm
  obtain ⟨q,hq,hxq⟩ := h x
  have hyq := (hits x y hp q hq).resolve_left hxq
  obtain ⟨z,hyz,eq⟩ : ∃ z, y ≠ z ∧ q = {y,z} := by
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (pairs q hq)
    simp only [mem_insert,mem_singleton] at hyq
    rcases hyq with rfl|rfl
    · exact ⟨v,huv,rfl⟩
    · exact ⟨u,huv.symm,pair_comm _ _⟩
  subst q
  have hxz : x ≠ z := fun e => hxq (by simp [e])
  obtain ⟨r,hr,hyr⟩ := h y
  have hxr := (hits x y hp r hr).resolve_right hyr
  have hzr := (hits y z hq r hr).resolve_left hyr
  rw [full r hr _ _ hxz hxr hzr] at hr
  refine ⟨x,y,z,hxy,hyz,hxz,Subset.antisymm ?_ (by simp [Finset.insert_subset_iff,hp,hr,hq])⟩
  intro u hu
  simp only [mem_insert,mem_singleton]
  rcases hits x y hp u hu with hx|hy
  · rcases hits y z hq u hu with hy|hz
    · exact Or.inl (full u hu _ _ hxy hx hy)
    · exact Or.inr (Or.inl (full u hu _ _ hxz hx hz))
  · rcases hits x z hr u hu with hx|hz
    · exact Or.inl (full u hu _ _ hxy hx hy)
    · exact Or.inr (Or.inr (full u hu _ _ hyz hy hz))

/-- Four mutually incident faces at a vertex use a common edge. -/
theorem four_rays (F : Finset (Finset α)) (h : 4 ≤ F.card)
    (pairs : ∀ p ∈ F, p.card = 2)
    (meet : ∀ p ∈ F, ∀ q ∈ F, ∃ x ∈ p, x ∈ q) :
    ∃ x, ∀ p ∈ F, x ∈ p := by
  rcases star_or_triangle F (card_pos.mp (by omega)) pairs meet with ht|⟨x,y,z,_,_,_,hf⟩
  · exact ht
  rw [hf] at h
  exact False.elim ((by decide : ¬4 ≤ 3) (h.trans card_le_three))

end Rays



section SharedDispersion

private lemma scaled_sine {x k : ℝ} (hx : x ∈ Set.Icc (0:ℝ) π)
    (hk : k ∈ Set.Icc (0:ℝ) 1) : k * sin x ≤ sin (k*x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hx
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    hk.1 (sub_nonneg.mpr hk.2) (by ring : k+(1-k) = 1)
  simpa only [smul_eq_mul,sin_zero,mul_zero,add_zero] using h

/-- Scaling the interior angular price by k costs at most k².
Here k ≤ 2/5 keeps the far endpoint of the dual inactive. -/
theorem dual_scale {w k : ℝ} (hw : w ∈ Set.Icc (0:ℝ) (π/2))
    (hk : k ∈ Set.Ioc (0:ℝ) (2/5)) :
    dual (k*sin w) ≤ k^2*(sin w*w + cos w - 1) := by
  have hk' : k ∈ Set.Icc (0:ℝ) 1 := ⟨hk.1.le,by linarith only [hk.2]⟩
  have hw' : w ∈ Set.Icc (0:ℝ) π := ⟨hw.1,by linarith [hw.2,pi_pos]⟩
  have hs : 0 ≤ sin w := sin_nonneg_of_mem_Icc hw'
  have hr : k * sin w ≤ k := mul_le_of_le_one_right hk.1.le (sin_le_one _)
  let s := arcsin (k*sin w)
  have hs0 : 0 ≤ s := arcsin_nonneg.mpr (mul_nonneg hk.1.le hs)
  have hs1 : s ≤ k*w := by
    have hu := arcsin_le_arcsin (scaled_sine hw' hk')
    rwa [arcsin_sin (by linarith [pi_pos,mul_nonneg hk.1.le hw.1] : -(π/2) ≤ k*w)
      ((mul_le_of_le_one_left hw.1 hk'.2).trans hw.2)] at hu
  let f := fun t => sin w*t + cos t - 1
  have hd (t) : HasDerivAt f (sin w - sin t) t := by
    simpa [f,sub_eq_add_neg] using
      ((((hasDerivAt_id' t).const_mul (sin w)).add (Real.hasDerivAt_cos t)).sub_const 1)
  have hmon : MonotoneOn f (Set.Icc 0 w) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have hst := interior_subset ht
    exact sub_nonneg.mpr (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hst.1,pi_pos]) hw.2 hst.2)
  have hsk : s/k ∈ Set.Icc (0:ℝ) w :=
    ⟨div_nonneg hs0 hk.1.le,(div_le_iff₀ hk.1).mpr (by rwa [mul_comm])⟩
  apply max_le
  · have hh : s/k/2 ∈ Set.Icc (0:ℝ) π := by
      constructor <;> linarith only [hsk.1,hsk.2,hw.2,pi_pos]
    have hn := scaled_sine hh hk'
    rw [show k*(s/k/2) = s/2 by field_simp [hk.1.ne']] at hn
    have hp := pow_le_pow_left₀ (mul_nonneg hk.1.le (sin_nonneg_of_mem_Icc hh)) hn 2
    have hc (x : ℝ) : cos x = 1 - 2 * sin (x/2)^2 := by
      rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [← cos_arcsin,show arcsin (k*sin w) = s from rfl, hc s]
    have hm := mul_le_mul_of_nonneg_left (hmon hsk ⟨hw.1,le_rfl⟩ hsk.2) (sq_nonneg k)
    unfold f at hm
    rw [hc (s/k)] at hm
    have he : k^2*(sin w*(s/k)) = k * sin w * s := by field_simp [hk.1.ne']
    linarith only [hp,hm,he]
  · have hp := mul_le_mul_of_nonneg_left
      (hmon ⟨le_rfl,hw.1⟩ ⟨hw.1,le_rfl⟩ hw.1) (sq_nonneg k)
    simp only [f,mul_zero,cos_zero,zero_add,sub_self] at hp
    exact (show k*sin w*π-2 ≤ 0 by
      linarith only [mul_le_mul_of_nonneg_right (hr.trans hk.2) pi_pos.le,pi_lt_four]).trans hp

/-- The angular price with tile coefficient two controls the chord at
every angle. This pays for all unchanged small scores. -/
theorem dispersion_chord {θ H : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) π)
    (hH : ∀ t ∈ Set.Icc (0:ℝ) 1, t*θ - 2*dual t - 2*dual (t/2) ≤ H) :
    2/5*(1-cos θ) ≤ H := by
  let w := min θ (π/2)
  have hw : w ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨le_min hθ.1 pi_div_two_pos.le,min_le_right _ _⟩
  have h : sin w*(θ-w) + cos θ - cos w ≥ 0 := by
    rcases le_total θ (π/2) with hc|hc
    · simp [w,min_eq_left hc]
    simp only [w,min_eq_right hc,sin_pi_div_two,cos_pi_div_two,one_mul]
    have hu := sin_le (x:=θ-π/2) (sub_nonneg.mpr hc)
    rw [sin_sub,cos_pi_div_two,sin_pi_div_two] at hu
    linarith only [hu]
  have hr := hH (2/5*sin w) ⟨mul_nonneg (by norm_num)
    (sin_nonneg_of_mem_Icc ⟨hw.1,by linarith [hw.2,pi_pos]⟩),by linarith [sin_le_one w]⟩
  rw [show 2/5*sin w/2 = 1/5*sin w by ring] at hr
  linarith only [h,hr,dual_scale hw (show (2:ℝ)/5 ∈ Set.Ioc (0:ℝ) (2/5)
    from ⟨by norm_num,le_rfl⟩),
    dual_scale hw (show (1:ℝ)/5 ∈ Set.Ioc (0:ℝ) (2/5) from ⟨by norm_num,by norm_num⟩)]

end SharedDispersion



/-- Scalar charge for simultaneous extraction and partial restoration.
At high angles the trial is tested against the affine dual line.
At small angles the chord estimate alone suffices. -/
theorem restored_price {R θ H : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) π)
    (hH : ∀ t ∈ Set.Icc (0:ℝ) 1, t*θ - 2*dual t - 2*dual (t/2) ≤ H)
    (trial : R ≤ (1-cos θ)/40 ∨
      3/4*(4/5+R) ≤ 159/100 - 724/1000*(π-θ))
    (line : 159/100 - 724/1000*π ≤ - 2*dual (724/1000) - 2*dual (724/1000/2)) :
    63/4*(min R (1/25)+1/21*(R-min R (1/25))) ≤ H := by
  rcases trial with h|h
  · linarith only [h,dispersion_chord hθ hH,cos_le_one θ,min_le_left R (1/25)]
  · linarith only [h,hH (724/1000) ⟨by norm_num,by norm_num⟩,line,min_le_right R (1/25)]

/-- A single set of graph prices pays for all marks and the specified
fraction of their retained changes. -/
theorem restored_budget {ι : Type*} (A : Finset ι) (R y d m : ι → ℝ)
    {S T : ℝ} (ht : 0 ≤ T)
    (hy : ∑ i ∈ A, y i ≤ S) (hd : ∑ i ∈ A, d i ≤ 12*(114/100)*S)
    (hm : ∑ i ∈ A, m i ≤ 6*(T/4))
    (h : ∀ i ∈ A, 63/4*(min (R i) (1/25)+1/21*(R i-min (R i) (1/25))) ≤
      2*y i + d i + 2*m i) :
    (∑ i ∈ A, min (R i) (1/25)) + 1/21*((∑ i ∈ A, R i) -
      ∑ i ∈ A, min (R i) (1/25)) ≤ 224/225*(S+T) := by
  have hu := sum_le_sum h
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at hu
  linarith only [hu, ht, hy, hd, hm]



section IncidentClassification
open StrongCouplingCrossing
variable {d n : ℕ}

/-- The two links of a face at a specified corner, in the positive
orientation used by the kernel. A coordinate update selects the
incoming or outgoing link even across the periodic seam. -/
def spokes (x : Site d n) (p : Plaquette d n) : Finset (Link d n) :=
  {(Function.update x p.2.val.1 (p.1 p.2.val.1), p.2.val.1),
   (Function.update x p.2.val.2 (p.1 p.2.val.2), p.2.val.2)}

theorem spokes_card (x : Site d n) (p : Plaquette d n) : (spokes x p).card = 2 := by
  simp [spokes, ne_of_lt p.2.property]

private lemma corner_link {p : Plaquette d n} {x : Site d n} (h : IsVertex p x)
    {i j : Fin d} (ha : axes p i j) :
    Function.update x i (p.1 i) = p.1 ∨ Function.update x i (p.1 i) = p.1 + step j := by
  have hn : i ≠ j := by
    have hh := p.2.property
    rcases ha with e|e <;> rw [e] at hh
    · exact ne_of_lt hh
    · exact (ne_of_lt hh).symm
  have he (k : Fin d) (hk : k ≠ j) : Function.update x i (p.1 i) k = p.1 k := by
    by_cases hki : k = i
    · simp [hki]
    rw [Function.update_of_ne hki]
    exact (h k).resolve_right (fun hs => by
      have hh := hs.1
      rcases ha with e|e <;> rw [e] at hh <;> exact hh.elim (by assumption) (by assumption))
  rcases h j with hj|hj
  · left
    ext k
    by_cases hk : k = j
    · rw [hk,Function.update_of_ne hn.symm,hj]
    exact he k hk
  right
  ext k
  by_cases hk : k = j
  · simp [hk,hn.symm,hj.2,step]
  simp [he k hk,step,hk]

theorem spokes_subset {x : Site d n} {p : Plaquette d n} (h : IsVertex p x) :
    spokes x p ⊆ support p := by
  intro l hl
  simp only [spokes,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · rcases corner_link h (show axes p p.2.val.1 p.2.val.2 from Or.inl rfl) with e|e
    · exact mem_image.mpr ⟨0,mem_univ _,Prod.ext e.symm rfl⟩
    · exact mem_image.mpr ⟨2,mem_univ _,Prod.ext e.symm rfl⟩
  rcases corner_link h (show axes p p.2.val.2 p.2.val.1 from Or.inr rfl) with e|e
  · exact mem_image.mpr ⟨3,mem_univ _,Prod.ext e.symm rfl⟩
  · exact mem_image.mpr ⟨1,mem_univ _,Prod.ext e.symm rfl⟩

private lemma spoke_of_edge (x : Site d n) {p : Plaquette d n} {l : Link d n}
    (h : l ∈ support p) : (Function.update x l.2 (l.1 l.2),l.2) ∈ spokes x p := by
  rw [support_parallel_coordinate p l h]
  obtain ⟨i,-,rfl⟩ := mem_image.mp h
  fin_cases i <;> simp [linkAt,spokes]

theorem spokes_disjoint (x : Site d n) {p q : Plaquette d n}
    (h : Disjoint (spokes x p) (spokes x q)) : Disjoint (support p) (support q) :=
  disjoint_left.mpr fun _ hp hq =>
    disjoint_left.mp h (spoke_of_edge x hp) (spoke_of_edge x hq)

/-- The three alternatives needed for the joint prices, on the actual
torus. The third alternative determines all three shared links. -/
theorem incident_cases {x : Site d n} {F : Finset (Plaquette d n)}
    (hne : F.Nonempty) (hx : ∀ p ∈ F, IsVertex p x) :
    (∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ Disjoint (support p) (support q)) ∨
    (∃ l, ∀ p ∈ F, l ∈ support p) ∨
    (F.card = 3 ∧ ∃ a b c : Link d n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
       F.image (spokes x) = {{a,b},{a,c},{b,c}}) := by
  have hi : Set.InjOn (spokes x) ↑F := by
    intro p hp q hq he
    by_contra hn
    have h := card_le_card (subset_inter (spokes_subset (hx p hp))
      (show spokes x p ⊆ support q by rw [he]; exact spokes_subset (hx q hq)))
    rw [spokes_card] at h
    exact (by decide : ¬2 ≤ 1) (h.trans (one_common_link hn))
  by_cases h : ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ Disjoint (support p) (support q)
  · exact Or.inl h
  right
  have hm : ∀ p ∈ F.image (spokes x), ∀ q ∈ F.image (spokes x), ∃ l ∈ p, l ∈ q := by
    intro p hp q hq
    obtain ⟨p,hpF,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hqF,rfl⟩ := mem_image.mp hq
    apply not_disjoint_iff.mp
    intro hd
    by_cases he : p = q
    · subst q
      have h₀ := disjoint_self.mp hd
      have hh := spokes_card x p
      simp [h₀] at hh
    exact h ⟨p,hpF,q,hqF,he,spokes_disjoint x hd⟩
  have hp : ∀ p ∈ F.image (spokes x), p.card = 2 := by
    intro p hp
    obtain ⟨p,_,rfl⟩ := mem_image.mp hp
    exact spokes_card _ _
  rcases star_or_triangle (F.image (spokes x)) (hne.image _) hp hm with ht|ht
  · obtain ⟨l,hl⟩ := ht
    exact Or.inl ⟨l,fun p h => spokes_subset (hx p h) (hl _ (mem_image_of_mem _ h))⟩
  refine Or.inr ⟨?_,ht⟩
  obtain ⟨a,b,c,hab,hbc,hac,h₁⟩ := ht
  rw [← card_image_of_injOn hi,h₁]
  have h₂ : ({a,b} : Finset _) ≠ {a,c} := by
    intro he
    have hu : b ∈ ({a,c} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hab.symm,hbc] at hu
  have h₃ : ({a,b} : Finset _) ≠ {b,c} := by
    intro he
    have hu : a ∈ ({b,c} : Finset _) := he ▸ mem_insert_self _ _
    simp [hab,hac] at hu
  have h₄ : ({a,c} : Finset _) ≠ {b,c} := by
    intro he
    have hu : a ∈ ({b,c} : Finset _) := he ▸ mem_insert_self _ _
    simp [hab,hac] at hu
  simp [h₂,h₃,h₄]

end IncidentClassification



section JointReserve
open StrongCouplingCrossing
variable {d n : ℕ}

/-- After the angular reductions, four marks leave either three
or four high faces at a single site. The three geometric tests below
use only the high faces, with no bound requested on the fourth
angle in the three-face case. Y is the sum on all four marks.
Each test includes its own loss for the turns to the antipode. -/
theorem joint_reserve {F : Finset (Plaquette d n)} {x : Site d n}
    (hc : F.card = 3 ∨ F.card = 4) (hx : ∀ p ∈ F, IsVertex p x)
    (t : Plaquette d n → ℝ) {Y E : ℝ}
    (high : F.card = 4 → Y + 37/4*(∑ p ∈ F, t p^2) ≤ 5158/1000)
    (three : F.card = 3 → Y + 361/52*(∑ p ∈ F, t p^2) ≤ 4714/1000 ∧
                           Y + 379/42*(∑ p ∈ F, t p^2) ≤ 5158/1000)
    (pair : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q) →
        516/100 ≤ E + 379/42 * (t p^2+t q^2))
    (star : ∀ l, (∀ p ∈ F, l ∈ support p) →
      (F.card = 3 → 4716/1000 ≤ E + 361/52*(∑ p ∈ F, t p^2)) ∧
      (F.card = 4 → 516/100 ≤ E + 37/4*(∑ p ∈ F, t p^2)))
    (triangle : ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      F.image (spokes x) = {{a,b},{a,c},{b,c}} →
      4716/1000 ≤ E + 87/13 * (∑ p ∈ F, t p^2)) :
    Y+2/1000 ≤ E := by
  have hn := sum_nonneg (s := F) (fun p _ => sq_nonneg (t p))
  rcases incident_cases (card_pos.mp (by omega)) hx with
      ⟨p,hp,q,hq,hpq,hd⟩|⟨l,hl⟩|⟨h,a,b,c,hab,hbc,hac,he⟩
  · have hh := pair p hp q hq hpq hd
    have hu : t p^2+t q^2 ≤ ∑ j ∈ F, t j^2 := by
      have h₂ : ({p,q} : Finset _) ⊆ F := by simp [insert_subset_iff,hp,hq]
      have h₃ := sum_le_sum_of_subset_of_nonneg h₂ (fun j _ _ => sq_nonneg (t j))
      simpa only [sum_pair hpq] using h₃
    rcases hc with h|h
    · linarith only [hu,hh,(three h).2]
    · linarith only [hn,hu,hh,high h]
  · rcases hc with h|h
    · linarith only [(star l hl).1 h,(three h).1]
    · linarith only [(star l hl).2 h, high h]
  · linarith only [hn, triangle a b c hab hbc hac he,(three h).1]

/-- Passing from the limiting price to the actual sum of four changes.
The small-energy case is paid directly by the charge on the original
plaquettes. The comparison at large energy uses the uniform upper
bound on each of the four limiting scores. -/
theorem joint_reserve_actual {Y E actual : ℝ} (hE : 0 ≤ E)
    (h : actual ≤ 143/160*E ∨
      (actual ≤ Y + 1/1000 ∧ Y ≤ 5158/1000 ∧ (E ≤ 516/100 → Y+2/1000 ≤ E))) :
    actual ≤ (1-2/100000)*E := by
  rcases h with h|⟨ha,hb,hc⟩
  · linarith
  rcases le_total E (516/100) with he|he
  · linarith only [ha,hc he,he]
  · linarith only [ha,hb,he]

end JointReserve


namespace PairCharge

open SU2WilsonAveragedCurvature SU2WilsonBlockIntegration SU2WilsonAveragedClassical
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_nonneg plaquetteAction plaquetteAction_apply)
open StrongCouplingCrossing

/-- Cost of the centered product in the actual order. The larger
variance can take the smaller coefficient. -/
theorem centered (P Q : PathIndex → ℍ) (hP : ∀ b, ‖P b‖ = 1) (hQ : ∀ b, ‖Q b‖ = 1)
    {a b : ℝ} (ha : 0 < a) (hab : 1 ≤ 4*a*b) :
    ‖average (fun i => P i * Q i) - average P * average Q‖ ≤
      a * (1-‖average P‖^2) + b * (1-‖average Q‖^2) := by
  let W i := (P i-average P)*(Q i-average Q)
  have he : average W = average (fun i => P i * Q i) - average P * average Q := by
    simp only [W,sub_mul,mul_sub,average_sub,average_mul_const,average_const_mul,average_const]
    abel
  have hh (i : PathIndex) : ‖W i‖ ≤ a * ‖P i - average P‖^2 + b * ‖Q i - average Q‖^2 := by
    unfold W
    rw [norm_mul]
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [sq_nonneg (2*a*‖P i-average P‖ - ‖Q i-average Q‖),
      mul_le_mul_of_nonneg_right hab (sq_nonneg ‖Q i-average Q‖)]
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  rw [← he, ← average_centered_norm_sq P hP, ← average_centered_norm_sq Q hQ]
  exact (average_norm_le W).trans (by linarith only [hs])

lemma radial (v : SU2) (q : ℍ) (hq : ‖q‖ ≤ 1) :
    ‖‖q‖ • quaternion v - q‖ ≤ √(2*(‖q‖-pairing v q)) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_quaternion,real_inner_smul_left]
  have h := mul_le_of_le_one_left
    (sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2) hq
  unfold pairing at h ⊢
  linarith only [h]

lemma product (v w q r : ℍ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    ‖v*w - q*r‖ ≤ (1-‖q‖*‖r‖) + ‖‖q‖ • v-q‖ + ‖‖r‖ • w-r‖ := by
  have h0 : ‖v*w - (‖q‖ • v)*(‖r‖ • w)‖ = 1-‖q‖*‖r‖ := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,
      show v*w-(‖q‖*‖r‖) • (v*w) = (1-‖q‖*‖r‖) • (v*w) by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
        ((mul_le_of_le_one_right (norm_nonneg _) hr).trans hq)),norm_mul,hv,hw,mul_one,mul_one]
  have h1 : ‖(‖q‖ • v)*(‖r‖ • w)-q*r‖ ≤ ‖‖q‖ • v-q‖ + ‖‖r‖ • w-r‖ := by
    rw [show (‖q‖ • v)*(‖r‖ • w)-q*r =
      (‖q‖ • v-q)*(‖r‖ • w) + q*(‖r‖ • w-r) by rw [sub_mul,mul_sub]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hw,mul_one]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hr)
      (mul_le_of_le_one_left (norm_nonneg _) hq)
  have hh := dist_triangle (v*w) ((‖q‖ • v)*(‖r‖ • w)) (q*r)
  simp only [dist_eq_norm_sub, h0] at hh
  exact hh.trans (by rw [add_assoc]; exact add_le_add le_rfl h1)


theorem pair (v w : SU2) (P Q : PathIndex → ℍ) (hP : ∀ b, ‖P b‖ = 1) (hQ : ∀ b, ‖Q b‖ = 1) :
    ‖quaternion v*quaternion w - average (fun i => P i * Q i)‖ ≤
      √(2*(‖average P‖-pairing v (average P))) + √(2*(‖average Q‖-pairing w (average Q))) +
      121/100 * ((1-‖average P‖^2)+(1-‖average Q‖^2)) := by
  have hp := norm_average_le_one P (fun i => (hP i).le)
  have hq := norm_average_le_one Q (fun i => (hQ i).le)
  have h := dist_triangle (quaternion v*quaternion w) (average P*average Q)
    (average (fun i => P i * Q i))
  simp only [dist_eq_norm_sub] at h
  rw [norm_sub_rev (average P*average Q)] at h
  have he := product _ _ _ _ (norm_quaternion v) (norm_quaternion w) hp hq
  have hv := radial v _ hp
  have hw := radial w _ hq
  rcases le_total ‖average P‖ ‖average Q‖ with hr|hr
  · have hc := centered P Q hP hQ (by norm_num : (0:ℝ) < 21/100)
      (by norm_num : (1:ℝ) ≤ 4*(21/100)*(121/100))
    nlinarith only [h,he,hv,hw,hc,mul_le_mul_of_nonneg_left hr (norm_nonneg (average P))]
  · have hc := centered P Q hP hQ (by norm_num : (0:ℝ) < 121/100)
      (by norm_num : (1:ℝ) ≤ 4*(121/100)*(21/100))
    nlinarith only [h,he,hv,hw,hc,mul_le_mul_of_nonneg_left hr (norm_nonneg (average Q))]

variable {n : ℕ}

theorem pair_path (V : Field n) (U : Field (doubleIndex n)) (l k : Link 4 n) :
    ‖quaternion (V l * V k) -
        average (fun b => quaternion (path U l b * path U k b))‖ ≤
      √(2*softGap V U l) + √(2*softGap V U k) +
      121/100 * ((1-‖mean U l‖^2)+(1-‖mean U k‖^2)) := by
  simp only [quaternion_mul]
  exact pair (V l) (V k) (fun b => quaternion (path U l b))
    (fun b => quaternion (path U k b)) (fun _ => norm_quaternion _) (fun _ => norm_quaternion _)


theorem halves (v : Fin 4 → SU2) :
    ‖quaternion (v 0 * v 1) - quaternion (v 3 * v 2)‖ =
      ‖quaternion (holonomy v) - 1‖ := by
  have he : v 0 * v 1 = holonomy v * (v 3 * v 2) := by unfold holonomy; group
  rw [he,quaternion_mul,← sub_one_mul, norm_mul,norm_quaternion,mul_one]

theorem opposite (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    ‖average (fun b => quaternion (path U (linkAt p 0) b * path U (linkAt p 1) b)) -
      average (fun b => quaternion (path U (linkAt p 3) b * path U (linkAt p 2) b))‖ ≤
      √(2 * (4 * sourceBudget U p)) := by
  let f (b : PathIndex) :=
    quaternion (path U (linkAt p 0) b * path U (linkAt p 1) b) -
    quaternion (path U (linkAt p 3) b * path U (linkAt p 2) b)
  rw [← average_sub]
  apply le_sqrt_of_sq_le
  have hv := SU2WilsonAveragedHessian.variance_nonneg f
  change 0 ≤ (1/16:ℝ) * ∑ b, ‖f b‖^2 - ‖average f‖^2 at hv
  have he (b) : ‖f b‖ = ‖quaternion (coherentLoop U p b) - 1‖ :=
    halves (fun i => path U (linkAt p i) b)
  simp_rw [he] at hv
  have hs := sum_le_sum (s := univ) (fun b _ => norm_coherent_loop_sq_le U p b)
  rw [← mul_sum] at hs
  change ‖average f‖^2 ≤ _
  unfold sourceBudget
  linarith only [hv,hs]

lemma penalty (V : Field n) (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    (∑ i : Fin 4, √(2*softGap V U (linkAt p i))) ≤
      √(8*∑ i : Fin 4, softGap V U (linkAt p i)) := by
  apply le_sqrt_of_sq_le
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin 4 => √(2*softGap V U (linkAt p i)))
  simp_rw [sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (softGap_nonneg V U _)),
    ← mul_sum, card_univ,Fintype.card_fin] at hs
  push_cast at hs
  linarith only [hs]


private lemma four_points (v w x y : ℍ) :
    ‖v-w‖ ≤ ‖v-x‖ + ‖x-y‖ + ‖w-y‖ := by
  have hh := dist_triangle v y w
  have he := dist_triangle v x y
  rw [dist_comm y w] at hh
  simp only [dist_eq_norm_sub] at hh he
  exact hh.trans (add_le_add he le_rfl)

/-- The four translated paths use the same translation bits. The
backward half of the plaquette has the reversed order of links. -/
theorem face (V : Field n) (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    potential (holonomy fun i => V (linkAt p i)) ≤
      16*sourceBudget U p + 16*(∑ i, softGap V U (linkAt p i)) +
      363/250 * ∑ i, (1-‖mean U (linkAt p i)‖^2) := by
  let v := fun i => V (linkAt p i)
  let m := fun i j => average (fun b => quaternion (path U (linkAt p i) b * path U (linkAt p j) b))
  have hs : ‖quaternion (holonomy v) - 1‖ ∈ Set.Icc (0:ℝ) 2 := by
    refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
    rw [norm_quaternion,norm_one]
    norm_num
  have hd : 0 ≤ ∑ i, (1-‖mean U (linkAt p i)‖^2) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_mean_le U _))
  have hk := sum_nonneg (s := univ) (fun i _ => softGap_nonneg V U (linkAt p i))
  have hh : ‖quaternion (holonomy v) - 1‖ ≤
      (√(2*(4*sourceBudget U p)) + √(8*∑ i, softGap V U (linkAt p i))) +
        121/100 * ∑ i, (1-‖mean U (linkAt p i)‖^2) := by
    rw [← halves v]
    refine (four_points _ _ (m 0 1) (m 3 2)).trans ?_
    have h₁ := pair_path V U (linkAt p 0) (linkAt p 1)
    have h₂ := pair_path V U (linkAt p 3) (linkAt p 2)
    have h₃ := opposite U p
    have h₄ := penalty V U p
    simp only [Fin.sum_univ_four,v,m] at h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]
  have h := WilsonBulkResponse.face_charge hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sourceBudget_nonneg U p)) hk hd hh
  rw [norm_quaternion_sub_one_sq] at h
  unfold v at h
  linarith only [h]

theorem total (V : Field n) (U : Field (doubleIndex n)) :
    totalAction n V ≤ 4*totalAction (doubleIndex n) U +
      96*softPenalty V U + 363/250 * 6 * ∑ l, (1-‖mean U l‖^2) := by
  have h := sum_le_sum (s := univ) (fun p _ => face V U p)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sourceBudget,
    sum_linkAt_total (softGap V U),sum_linkAt_total (fun l => 1-‖mean U l‖^2)] at h
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  unfold softPenalty softGap at *
  linarith only [h]

/-- The factor 24 holds for every pair of fields, including vanishing
path means. The dispersion is charged jointly across all planes. -/
theorem total_le (V : Field n) (U : Field (doubleIndex n)) :
    totalAction n V ≤ 24 * classicalAction 4 V U := by
  unfold classicalAction
  linarith only [total V U, WilsonPathDispersion.dispersion_total U,
    totalAction_nonneg (doubleIndex n) U]

theorem marked_le (A : Finset (Plaquette 4 n)) (V : Field n) (U : Field (doubleIndex n)) :
    ∑ p ∈ A, plaquetteAction p V ≤ 24 * classicalAction 4 V U := by
  refine le_trans ?_ (total_le V U)
  rw [totalAction,ContinuousMap.sum_apply]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_
  intro p _ _
  rw [plaquetteAction_apply]
  exact (potential_bounds _).1

end PairCharge

end Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
