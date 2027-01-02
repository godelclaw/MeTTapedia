import Mettapedia.ProbabilityTheory.FiniteExponentialSources
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quadratic insertions from normalized selected exponential sources

If nonnegative observables are bounded by delta and their selected linear
sources at rate sigma beta have entropy H per index, the quadratic source
at rate t beta has entropy at most

  64 t (H + 1)^2 / (sigma^2 beta)

per selected index, provided 4 t delta <= sigma and
4 t (H + 1)^2 <= sigma^2 beta. The proof normalizes every selected linear
source before a finite Bernoulli expansion. It assumes no independence.
The empty selected source keeps the measure normalization explicit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical
namespace Mettapedia.ProbabilityTheory.FiniteExponentialSources

private lemma exponential_increment_le (u : ℝ) : Real.exp u-1≤u*Real.exp u := by
  have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  have he : Real.exp (-u)*Real.exp u=1:=by rw [←Real.exp_add];simp
  nlinarith only [h,he]

lemma centered_square_increment {a b H : ℝ} (ha : 0≤a) (hb : 0≤b) (hH : 0≤H)
    (hsmall : 4*b*(H+1)^2≤1) (hcut : b*a^2≤a/4) :
    Real.exp (b*a^2)-1≤(32*b*(H+1)^2)*(1+Real.exp (a-H)) := by
  have hh : 1≤(H+1)^2:=by nlinarith only [hH,sq_nonneg H]
  have hc : 0≤32*b*(H+1)^2:=by positivity
  by_cases h : a≤2*(H+1)
  · have hs : a^2≤4*(H+1)^2:=by nlinarith only [ha,hH,h]
    have hu : b*a^2≤1:=by nlinarith only [mul_le_mul_of_nonneg_left hs hb,hsmall]
    have he : Real.exp (b*a^2)≤3 :=
      (Real.exp_le_exp.mpr hu).trans Real.exp_one_lt_three.le
    have hi:=(exponential_increment_le (b*a^2)).trans
      (mul_le_mul_of_nonneg_left he (by positivity : 0≤b*a^2))
    have hbnd : Real.exp (b*a^2)-1≤32*b*(H+1)^2:=by
      nlinarith only [hi,mul_le_mul_of_nonneg_left hs hb,mul_nonneg hb (sq_nonneg (H+1))]
    exact hbnd.trans (by nlinarith only [mul_nonneg hc (Real.exp_pos (a-H)).le])
  · have hp:=Real.pow_div_factorial_le_exp (a/4) (by positivity) 2
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,mul_one] at hp
    have hs : a^2≤32*Real.exp (a/4):=by nlinarith only [hp]
    have hex : Real.exp (a/4)*Real.exp (a/4)=Real.exp (a/2):=by rw [←Real.exp_add];congr 1;ring
    have he : Real.exp (a/2)≤Real.exp (a-H):=Real.exp_le_exp.mpr (by linarith only [h])
    calc
      _≤b*a^2*Real.exp (b*a^2):=exponential_increment_le _
      _≤b*a^2*Real.exp (a/4):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcut) (by positivity)
      _≤(32*b*Real.exp (a/4))*Real.exp (a/4):=mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_left hs hb]) (Real.exp_pos _).le
      _=32*b*Real.exp (a/2):=by rw [mul_assoc,hex]
      _≤32*b*Real.exp (a-H):=mul_le_mul_of_nonneg_left he (by positivity)
      _≤(32*b*(H+1)^2)*Real.exp (a-H):=mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0≤32*b)) (Real.exp_pos _).le
      _≤_:=(le_add_of_nonneg_left hc).trans_eq (by ring)

/-- Normalized selected sources pay clipped quadratic insertions with a
polynomial entropy constant and an inverse-beta gain, without independence. -/
theorem clipped_square_source {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Finset ι) (f : ι→Ω→ℝ)
    {σ β t δ H : ℝ} (hσ : 0<σ) (hβ : 0<β) (ht : 0≤t) (hH : 0≤H)
    (hδ : 4*t*δ≤σ) (hthermal : 4*t*(H+1)^2≤σ^2*β)
    (hm : ∀i,Measurable (f i)) (hf : ∀i x,0≤f i x ∧ f i x≤δ)
    (hi : ∀S∈T.powerset,Integrable (fun x=>Real.exp (σ*β*∑i∈S,f i x)) μ)
    (hb : ∀S∈T.powerset,(∫x,Real.exp (σ*β*∑i∈S,f i x) ∂μ)≤Real.exp (H*(S.card:ℝ))) :
    Integrable (fun x=>Real.exp (t*β*∑i∈T,(f i x)^2)) μ ∧
    (∫x,Real.exp (t*β*∑i∈T,(f i x)^2) ∂μ)≤
      Real.exp ((64*t*(H+1)^2/(σ^2*β))*(T.card:ℝ)) := by
  let b:=t/(σ^2*β)
  let c:=32*b*(H+1)^2
  have hb0 : 0≤b:=by dsimp only [b];positivity
  have hc : 0≤c:=by dsimp only [c];positivity
  have hd : 0<1+2*c:=by positivity
  let w:=fun _ : ι=>c/(1+2*c)
  let g:=fun i x=>Real.exp (σ*β*f i x-H)
  have hsmall : 4*b*(H+1)^2≤1:=by
    have he : 4*b*(H+1)^2=(4*t*(H+1)^2)/(σ^2*β):=by dsimp only [b];ring
    rw [he]
    exact (div_le_one (mul_pos (sq_pos_of_pos hσ) hβ)).mpr hthermal
  have hgi (S : Finset ι) (hS : S∈T.powerset) : Integrable (fun x=>∏i∈S,g i x) μ := by
    have he (x : Ω) : (∏i∈S,g i x)=Real.exp (-(H*(S.card:ℝ)))*Real.exp (σ*β*∑i∈S,f i x):=by
      dsimp only [g]
      rw [←Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    exact (hi S hS).const_mul _
  have hgb (S : Finset ι) (hS : S∈T.powerset) : (∫x,∏i∈S,g i x ∂μ)≤1 := by
    have he (x : Ω) : (∏i∈S,g i x)=Real.exp (-(H*(S.card:ℝ)))*Real.exp (σ*β*∑i∈S,f i x):=by
      dsimp only [g]
      rw [←Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←Real.exp_add]
      congr 1
      ring
    simp_rw [he,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hb S hS) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add];simp
  have hw0 (i : ι) : 0≤w i:=div_nonneg hc hd.le
  have hw1 (i : ι) : w i≤1:=(div_le_one hd).mpr (by linarith only [hc])
  let M:=fun x=>∏i∈T,(w i*g i x+(1-w i))
  have hMi:=mixture_integrable μ T w g hgi
  have hMb:=integral_mixture_le_one μ T w g hw0 hw1 hgi hgb
  have hpoint (x : Ω) : Real.exp (t*β*∑i∈T,(f i x)^2)≤(1+2*c)^T.card*M x := by
    rw [mul_sum,Real.exp_sum,←prod_const,←prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _=>(Real.exp_pos _).le)
    intro i _
    have ha : 0≤σ*β*f i x:=by positivity [((hf i x).1)]
    have hu : b*(σ*β*f i x)^2=t*β*(f i x)^2:=by dsimp only [b];field_simp
    have hcut : b*(σ*β*f i x)^2≤(σ*β*f i x)/4:=by
      rw [hu]
      have h:=mul_le_mul_of_nonneg_left (hf i x).2 (by positivity : 0≤4*t)
      have hh:=mul_le_mul_of_nonneg_right (h.trans hδ) (mul_nonneg hβ.le (hf i x).1)
      nlinarith only [hh]
    have h:=centered_square_increment ha hb0 hH hsmall hcut
    rw [hu] at h
    have he : (1+2*c)*(w i*g i x+(1-w i))=1+c+c*g i x:=by dsimp only [w];field_simp;ring
    rw [he]
    dsimp only [c,g] at h ⊢
    nlinarith only [h]
  have hmexp : Measurable (fun x=>Real.exp (t*β*∑i∈T,(f i x)^2)):=
    ((Finset.measurable_sum _ (fun i _=>(hm i).pow_const 2)).const_mul _).exp
  have hfi : Integrable (fun x=>Real.exp (t*β*∑i∈T,(f i x)^2)) μ:=
    (hMi.const_mul ((1+2*c)^T.card)).mono' hmexp.aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact hpoint x))
  refine ⟨hfi,?_⟩
  calc
    _≤∫x,(1+2*c)^T.card*M x ∂μ:=integral_mono hfi (hMi.const_mul _) hpoint
    _≤(1+2*c)^T.card:=by rw [integral_const_mul];exact (mul_le_mul_of_nonneg_left hMb (pow_nonneg hd.le _)).trans_eq (mul_one _)
    _≤(Real.exp (2*c))^T.card:=pow_le_pow_left₀ hd.le (by simpa only [add_comm] using Real.add_one_le_exp (2*c)) _
    _=Real.exp ((64*t*(H+1)^2/(σ^2*β))*(T.card:ℝ)):=by rw [←Real.exp_nat_mul];congr 1;dsimp only [c,b];ring
end Mettapedia.ProbabilityTheory.FiniteExponentialSources
