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

end Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
