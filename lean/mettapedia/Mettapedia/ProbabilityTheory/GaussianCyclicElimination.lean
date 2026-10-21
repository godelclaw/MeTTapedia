import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
/-!
# Exact finite cyclic Gaussian elimination

Character orthogonality and finite geometric sums give the massive cyclic
resolvent, its massless first and second moments, and the exact determinant
product. The normalized geometric averaging filter composes without loss;
its one-weight and squared-weight contractions retain all contact terms.

Positive real mass has an explicit pole beyond one and a positive amplitude.
The unit-phase bounds, root coordinates and three-point resolvent inequality
apply to the finite cyclic sums themselves. The scalar pairing lemma
compares a positive twist factor with a negative one of no larger radius;
it assumes no spectral or gauge-theoretic identification.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter
open scoped Classical ComplexOrder Topology
namespace Mettapedia.ProbabilityTheory.GaussianCyclicElimination

lemma character_one_period (L : ℕ) [NeZero L] (χ : AddChar (ZMod L) ℂ) :
    χ 1^L=1 := by
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one]
  simp only [ZMod.natCast_self,AddChar.map_zero_eq_one]

lemma character_geom_sum (L : ℕ) [NeZero L] (b : ℂ) :
    (∑χ : AddChar (ZMod L) ℂ,∑j ∈ range L,(b*χ 1)^j)=(L:ℂ) := by
  have hj (j : ℕ) (h : j<L) : (j : ZMod L)=0 ↔ j=0 := by
    constructor
    · intro hz
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff j L).mp hz) h
    · intro hz
      simp only [hz,Nat.cast_zero]
  simp_rw [mul_pow,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one]
  rw [sum_comm]
  have he (j : ℕ) (h : j∈range L) :
      (∑χ : AddChar (ZMod L) ℂ,b^j*χ (j : ZMod L))=
        if j=0 then (L:ℂ) else 0 := by
    rw [←mul_sum,AddChar.sum_apply_eq_ite]
    simp only [hj j (mem_range.mp h),ZMod.card]
    split_ifs with hz
    · simp only [hz,pow_zero,one_mul]
    · simp only [mul_zero]
  rw [sum_congr rfl he]
  simp only [sum_ite_eq',mem_range,NeZero.pos L,ite_true]

/-- Exact finite alias resolvent. No limiting series is used. -/
theorem character_resolvent_sum (L : ℕ) [NeZero L] (b : ℂ) (hb : 1-b^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(1-b*χ 1)⁻¹)=(L:ℂ)/(1-b^L) := by
  have hg (χ : AddChar (ZMod L) ℂ) :
      (∑j ∈ range L,(b*χ 1)^j)*(1-b*χ 1)=1-b^L := by
    rw [geom_sum_mul_neg,mul_pow,character_one_period,mul_one]
  have hn (χ : AddChar (ZMod L) ℂ) : 1-b*χ 1≠0 := by
    intro h
    have hh:=hg χ
    rw [h,mul_zero] at hh
    exact hb hh.symm
  have hi (χ : AddChar (ZMod L) ℂ) :
      (1-b*χ 1)⁻¹=(∑j ∈ range L,(b*χ 1)^j)/(1-b^L) := by
    apply (eq_div_iff hb).2
    rw [←hg χ]
    field_simp [hn χ]
  simp_rw [hi]
  rw [←sum_div,character_geom_sum]

def negCharEquiv (L : ℕ) : AddChar (ZMod L) ℂ ≃ AddChar (ZMod L) ℂ where
  toFun χ:=χ.compAddMonoidHom (-AddMonoidHom.id (ZMod L))
  invFun χ:=χ.compAddMonoidHom (-AddMonoidHom.id (ZMod L))
  left_inv χ:=by ext x;change χ (- -x)=χ x;rw [neg_neg]
  right_inv χ:=by ext x;change χ (- -x)=χ x;rw [neg_neg]

lemma negCharEquiv_apply (L : ℕ) (χ : AddChar (ZMod L) ℂ) :
    (negCharEquiv L χ) 1=(χ 1)⁻¹ := by
  change χ (-1)=(χ 1)⁻¹
  exact AddChar.map_neg_eq_inv χ 1

lemma inverse_character_resolvent_sum (L : ℕ) [NeZero L] (b : ℂ) (hb : 1-b^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(1-b*(χ 1)⁻¹)⁻¹)=(L:ℂ)/(1-b^L) := by
  have he:=Equiv.sum_comp (negCharEquiv L) (fun χ : AddChar (ZMod L) ℂ=>(1-b*χ 1)⁻¹)
  simp_rw [negCharEquiv_apply] at he
  rw [he]
  exact character_resolvent_sum L b hb

lemma one_sub_mul_char_ne_zero (L : ℕ) [NeZero L] (b : ℂ) (hb : 1-b^L≠0)
    (χ : AddChar (ZMod L) ℂ) : 1-b*χ 1≠0 := by
  intro h
  have hp:=congrArg (fun q : ℂ=>q^L) (sub_eq_zero.mp h)
  rw [mul_pow,character_one_period,mul_one,one_pow] at hp
  exact hb (sub_eq_zero.mpr hp)

lemma quadratic_resolvent_partial_fraction (r q : ℂ) (hr : r≠0) (hq : q≠0)
    (hp : 1-r*q≠0) (hm : 1-r/q≠0) (h2 : 1-r^2≠0) :
    (r+r⁻¹-q-q⁻¹)⁻¹=
      r/(1-r^2)*((1-r*q)⁻¹+(1-r/q)⁻¹-1) := by
  have hf : r+r⁻¹-q-q⁻¹=(1-r*q)*(1-r/q)/r := by field_simp;ring
  have hab : (1-r*q)+(1-r/q)-(1-r*q)*(1-r/q)=1-r^2 := by
    field_simp [hq]
    ring
  have halg (a b c : ℂ) (ha : a≠0) (hb : b≠0) (hc : c≠0)
      (he : a+b-a*b=c) : r/(a*b)=r/c*(a⁻¹+b⁻¹-1) := by
    field_simp [ha,hb,hc]
    linear_combination -he
  rw [hf,inv_div]
  exact halg _ _ _ hp hm h2 hab

/-- Finite time-alias resolvent for the massive cyclic Laplacian. -/
theorem massive_character_resolvent_sum (L : ℕ) [NeZero L] (r z : ℂ)
    (hr : r≠0) (hz : z≠0) (h2 : 1-r^2≠0)
    (hp : 1-(r*z)^L≠0) (hm : 1-(r/z)^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(r+r⁻¹-z*χ 1-(z*χ 1)⁻¹)⁻¹)=
      r/(1-r^2)*((L:ℂ)/(1-(r*z)^L)+(L:ℂ)/(1-(r/z)^L)-(L:ℂ)) := by
  have he (χ : AddChar (ZMod L) ℂ) :
      (r+r⁻¹-z*χ 1-(z*χ 1)⁻¹)⁻¹=
        r/(1-r^2)*((1-(r*z)*χ 1)⁻¹+(1-(r/z)*(χ 1)⁻¹)⁻¹-1) := by
    have hc : χ 1≠0:=(χ.val_isUnit 1).ne_zero
    have hpχ : 1-r*(z*χ 1)≠0:=by
      simpa only [mul_assoc] using one_sub_mul_char_ne_zero L (r*z) hp χ
    have hdiv : r/(z*χ 1)=(r/z)*(χ 1)⁻¹ := by field_simp [hz,hc]
    have hmχ : 1-r/(z*χ 1)≠0:=by
      rw [hdiv]
      have h:=one_sub_mul_char_ne_zero L (r/z) hm (negCharEquiv L χ)
      rw [negCharEquiv_apply] at h
      exact h
    rw [quadratic_resolvent_partial_fraction r _ hr (mul_ne_zero hz hc) hpχ hmχ h2]
    simp only [hdiv,mul_assoc]
  simp_rw [he]
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,character_resolvent_sum L (r*z) hp,
    inverse_character_resolvent_sum L (r/z) hm]
  simp only [sum_const,card_univ,AddChar.card_eq,ZMod.card,nsmul_eq_mul,mul_one]

/-- A positive mode dominates a negative mode with no larger inside radius.
This is the exact scalar pairing inequality; it assumes no spectral dictionary. -/
theorem paired_twist_factor (r s c : ℝ) (hr : 0≤r) (hrs : s≤r) (hr1 : r<1)
    (hs : 0≤s) (hc : -1≤c) (hc1 : c≤1) :
    (1-r)^2*(1+s)^2≤(1-2*r*c+r^2)*(1+2*s*c+s^2) := by
  have hs1 : s≤1:=hrs.trans hr1.le
  have hprod : r*s≤1 := by
    have h:=mul_le_mul hr1.le hs1 hs (by norm_num : (0:ℝ)≤1)
    simpa only [mul_one] using h
  have hsub : 0≤r-s:=sub_nonneg.mpr hrs
  have hinv : 0≤1-r*s:=sub_nonneg.mpr hprod
  have hcm : 0≤1-c:=sub_nonneg.mpr hc1
  have hcp : 0≤1+c:=by linarith
  have hnonneg : 0≤2*(1-c)*((r-s)*(1-r*s)+2*r*s*(1+c)) := by positivity
  calc
    _≤(1-r)^2*(1+s)^2+2*(1-c)*((r-s)*(1-r*s)+2*r*s*(1+c)):=
      le_add_of_nonneg_right hnonneg
    _=_:=by ring

theorem paired_twist_log_nonneg (r s c : ℝ) (hr : 0≤r) (hrs : s≤r) (hr1 : r<1)
    (hs : 0≤s) (hc : -1≤c) (hc1 : c≤1) :
    0≤Real.log ((1-2*r*c+r^2)/(1-r)^2)+
      Real.log ((1+2*s*c+s^2)/(1+s)^2) := by
  have hs1 : s<1:=hrs.trans_lt hr1
  have hcp : 0≤1+c:=by linarith
  have hcm : 0≤1-c:=sub_nonneg.mpr hc1
  have hd : 0<(1-r)^2:=sq_pos_of_pos (by linarith)
  have he : 0<(1+s)^2:=sq_pos_of_pos (by linarith)
  have hf : 0<1-2*r*c+r^2 := by
    have hp : 0≤2*r*(1-c):=by positivity
    nlinarith
  have hg : 0<1+2*s*c+s^2 := by
    have hp : 0≤2*s*(1+c):=by positivity
    have hsq : 0<(1-s)^2:=sq_pos_of_pos (by linarith)
    nlinarith
  have hpair := paired_twist_factor r s c hr hrs hr1 hs hc hc1
  have hprod : 1≤((1-2*r*c+r^2)/(1-r)^2)*((1+2*s*c+s^2)/(1+s)^2) := by
    rw [div_mul_div_comm]
    exact (one_le_div₀ (mul_pos hd he)).mpr hpair
  rw [←Real.log_mul (ne_of_gt (div_pos hf hd)) (ne_of_gt (div_pos hg he))]
  exact Real.log_nonneg hprod

lemma character_one_injective (L : ℕ) [NeZero L] :
    Function.Injective (fun χ : AddChar (ZMod L) ℂ=>χ 1) := by
  intro χ ψ h
  change χ 1=ψ 1 at h
  ext x
  have he (ρ : AddChar (ZMod L) ℂ) : ρ x=ρ 1^x.val := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [he χ,he ψ,h]

lemma character_one_image (L : ℕ) [NeZero L] :
    univ.image (fun χ : AddChar (ZMod L) ℂ=>χ 1)=Polynomial.nthRootsFinset L (1:ℂ) := by
  have hsub : univ.image (fun χ : AddChar (ZMod L) ℂ=>χ 1)⊆Polynomial.nthRootsFinset L (1:ℂ) := by
    intro z hz
    obtain ⟨χ,_,rfl⟩:=mem_image.mp hz
    exact (Polynomial.mem_nthRootsFinset (NeZero.pos L) 1).mpr (character_one_period L χ)
  have hi : (univ.image (fun χ : AddChar (ZMod L) ℂ=>χ 1)).card=L := by
    rw [card_image_of_injective _ (character_one_injective L),card_univ,AddChar.card_eq,ZMod.card]
  have hr : (Polynomial.nthRootsFinset L (1:ℂ)).card=L:=
    (Complex.isPrimitiveRoot_exp L (NeZero.ne L)).card_nthRootsFinset
  exact eq_of_subset_of_card_le hsub (by rw [hi,hr])

lemma character_linear_product (L : ℕ) [NeZero L] (x : ℂ) :
    (∏χ : AddChar (ZMod L) ℂ,(x-χ 1))=x^L-1 := by
  have h:=Polynomial.X_pow_sub_one_eq_prod (NeZero.pos L)
    (Complex.isPrimitiveRoot_exp L (NeZero.ne L))
  have he:=congrArg (Polynomial.eval x) h
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_prod,Polynomial.eval_C] at he
  rw [he]
  rw [←character_one_image L]
  exact (prod_image (fun a _ b _ hab=>character_one_injective L hab)).symm

/-- Exact cyclic determinant factor, retaining every character once. -/
theorem character_factor_product (L : ℕ) [NeZero L] (b : ℂ) :
    (∏χ : AddChar (ZMod L) ℂ,(1-b*χ 1))=1-b^L := by
  by_cases hb : b=0
  · simp only [hb,zero_mul,sub_zero,prod_const_one,zero_pow (NeZero.ne L)]
  have he (χ : AddChar (ZMod L) ℂ) : 1-b*χ 1=b*(b⁻¹-χ 1) := by field_simp [hb]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,AddChar.card_eq,ZMod.card,character_linear_product]
  have hp : b^L*(b⁻¹)^L=1 := by
    rw [←mul_pow,mul_inv_cancel₀ hb,one_pow]
  calc
    _=b^L*(b⁻¹)^L-b^L:=by ring
    _=_:=by rw [hp]

lemma character_resolvent_derivative_sum (L : ℕ) [NeZero L] (b : ℂ) (hb : 1-b^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,χ 1/(1-b*χ 1)^2)=
      (L:ℂ)^2*b^(L-1)/(1-b^L)^2 := by
  have hχ (χ : AddChar (ZMod L) ℂ) :
      HasDerivAt (fun w : ℂ=>(1-w*χ 1)⁻¹) (χ 1/(1-b*χ 1)^2) b := by
    have h:=((hasDerivAt_const b (1:ℂ)).sub ((hasDerivAt_id b).mul_const (χ 1))).fun_inv
      (one_sub_mul_char_ne_zero L b hb χ)
    convert! h using 1 <;> simp only [Pi.sub_apply,id_eq,zero_sub,one_mul,neg_neg]
  have hsum : HasDerivAt (fun w : ℂ=>∑χ : AddChar (ZMod L) ℂ,(1-w*χ 1)⁻¹)
      (∑χ : AddChar (ZMod L) ℂ,χ 1/(1-b*χ 1)^2) b:=HasDerivAt.fun_sum (fun χ _=>hχ χ)
  have hexp : HasDerivAt (fun w : ℂ=>(L:ℂ)/(1-w^L))
      ((L:ℂ)^2*b^(L-1)/(1-b^L)^2) b := by
    have h:=(((hasDerivAt_const b (1:ℂ)).sub (hasDerivAt_pow L b)).fun_inv hb).const_mul (L:ℂ)
    convert! h using 1 <;> simp only [Pi.sub_apply,id_eq,zero_sub,neg_neg,div_eq_mul_inv] <;> ring
  have hc : ContinuousAt (fun w : ℂ=>1-w^L) b:=continuousAt_const.sub (continuousAt_id.pow L)
  have he : (fun w : ℂ=>∑χ : AddChar (ZMod L) ℂ,(1-w*χ 1)⁻¹)=ᶠ[𝓝 b]
      (fun w : ℂ=>(L:ℂ)/(1-w^L)) :=
    (hc.eventually_ne hb).mono (fun w hw=>character_resolvent_sum L w hw)
  exact (hsum.congr_of_eventuallyEq he.symm).unique hexp

/-- The inverse-phase Laurent symbol, agreeing with the scalar Maxwell
Laplacian on unit phases. -/
def cycleSymbol (z : ℂ) : ℂ:=2-z-z⁻¹

lemma cycleSymbol_eq (z : ℂ) (hz : z≠0) : cycleSymbol z=-(1-z)^2/z := by
  unfold cycleSymbol
  field_simp [hz]
  ring

lemma cycleSymbol_ne_zero (z : ℂ) (hz : z≠0) (h1 : 1-z≠0) : cycleSymbol z≠0 := by
  rw [cycleSymbol_eq z hz]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h1)) hz

lemma cycleSymbol_inv (z : ℂ) (hz : z≠0) (h1 : 1-z≠0) :
    (cycleSymbol z)⁻¹=-z/(1-z)^2 := by
  rw [cycleSymbol_eq z hz,inv_div]
  simp only [div_neg,neg_div]

/-- Exact massless time-alias sum, with the zero phase explicitly excluded. -/
theorem massless_character_resolvent_sum (L : ℕ) [NeZero L] (z : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(cycleSymbol (z*χ 1))⁻¹)=
      (L:ℂ)^2*(cycleSymbol (z^L))⁻¹ := by
  have hp : z*z^(L-1)=z^L := by
    rw [←pow_succ']
    congr 1
    exact Nat.sub_add_cancel NeZero.one_le
  have he (χ : AddChar (ZMod L) ℂ) : (cycleSymbol (z*χ 1))⁻¹=
      -z*(χ 1/(1-z*χ 1)^2) := by
    rw [cycleSymbol_inv _ (mul_ne_zero hz (χ.val_isUnit 1).ne_zero)
      (one_sub_mul_char_ne_zero L z h1 χ)]
    ring
  simp_rw [he]
  rw [←mul_sum,character_resolvent_derivative_sum L z h1,
    cycleSymbol_inv _ (pow_ne_zero L hz) h1]
  calc
    _=-(L:ℂ)^2*(z*z^(L-1))/(1-z^L)^2:=by ring
    _=_:=by rw [hp];ring

def cycleEuler (z : ℂ) : ℂ:=(z-z⁻¹)/(cycleSymbol z)^2

lemma hasDerivAt_cycleInv (z : ℂ) (hz : z≠0) (hl : cycleSymbol z≠0) :
    HasDerivAt (fun w : ℂ=>(cycleSymbol w)⁻¹) (cycleEuler z/z) z := by
  have hd : HasDerivAt cycleSymbol (-1+z⁻¹^2) z := by
    have h:=((hasDerivAt_const z (2:ℂ)).sub (hasDerivAt_id z)).sub (hasDerivAt_inv hz)
    convert! h using 1 <;> simp only [cycleSymbol,Pi.sub_apply,id_eq,zero_sub] <;> field_simp [hz] <;> ring
  have h:=hd.fun_inv hl
  convert! h using 1 <;> simp only [cycleEuler] <;> field_simp [hz,hl] <;> ring

lemma hasDerivAt_cycleEuler (z : ℂ) (hz : z≠0) (hl : cycleSymbol z≠0) :
    HasDerivAt cycleEuler (((cycleSymbol z)⁻¹-6*(cycleSymbol z)⁻¹^2)/z) z := by
  have hd : HasDerivAt cycleSymbol (-1+z⁻¹^2) z := by
    have h:=((hasDerivAt_const z (2:ℂ)).sub (hasDerivAt_id z)).sub (hasDerivAt_inv hz)
    convert! h using 1 <;> simp only [cycleSymbol,Pi.sub_apply,id_eq,zero_sub] <;> field_simp [hz] <;> ring
  have hn:= (hasDerivAt_id z).sub (hasDerivAt_inv hz)
  have h:=hn.fun_div (hd.pow 2) (pow_ne_zero 2 hl)
  convert! h using 1
  simp only [Pi.pow_apply,Pi.sub_apply,id_eq,Nat.reduceSub,pow_one]
  field_simp [hz,hl]
  simp only [cycleSymbol]
  field_simp [hz]
  ring

lemma euler_comp_mul (f : ℂ → ℂ) (z w d : ℂ) (hz : z≠0) (hw : w≠0)
    (hf : HasDerivAt f (d/(z*w)) (z*w)) :
    HasDerivAt (fun q : ℂ=>f (q*w)) (d/z) z := by
  have h:=hf.comp z ((hasDerivAt_id z).mul_const w)
  convert! h using 1
  field_simp [hz,hw]

lemma euler_comp_pow (L : ℕ) [NeZero L] (f : ℂ → ℂ) (z d : ℂ) (hz : z≠0)
    (hf : HasDerivAt f (d/z^L) (z^L)) :
    HasDerivAt (fun q : ℂ=>f (q^L)) ((L:ℂ)*d/z) z := by
  have hp : z*z^(L-1)=z^L := by
    rw [←pow_succ']
    congr 1
    exact Nat.sub_add_cancel NeZero.one_le
  have h:=hf.comp z (hasDerivAt_pow L z)
  convert! h using 1
  rw [←hp]
  field_simp [hz,pow_ne_zero (L-1) hz]

lemma cycleEuler_character_sum (L : ℕ) [NeZero L] (z : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,cycleEuler (z*χ 1))=(L:ℂ)^3*cycleEuler (z^L) := by
  have hχ (χ : AddChar (ZMod L) ℂ) :
      HasDerivAt (fun w : ℂ=>(cycleSymbol (w*χ 1))⁻¹) (cycleEuler (z*χ 1)/z) z := by
    have hq : z*χ 1≠0:=mul_ne_zero hz (χ.val_isUnit 1).ne_zero
    exact euler_comp_mul _ z (χ 1) _ hz (χ.val_isUnit 1).ne_zero
      (hasDerivAt_cycleInv _ hq (cycleSymbol_ne_zero _ hq (one_sub_mul_char_ne_zero L z h1 χ)))
  have hsum:=HasDerivAt.fun_sum (u:=univ) (fun χ _=>hχ χ)
  rw [←sum_div] at hsum
  have hpow:=euler_comp_pow L (fun w : ℂ=>(cycleSymbol w)⁻¹) z (cycleEuler (z^L)) hz
    (hasDerivAt_cycleInv _ (pow_ne_zero L hz) (cycleSymbol_ne_zero _ (pow_ne_zero L hz) h1))
  have hexp : HasDerivAt (fun w : ℂ=>(L:ℂ)^2*(cycleSymbol (w^L))⁻¹)
      ((L:ℂ)^3*cycleEuler (z^L)/z) z := by
    convert! hpow.const_mul ((L:ℂ)^2) using 1 <;> ring
  have hz' : ∀ᶠw : ℂ in 𝓝 z,w≠0:=continuousAt_id.eventually_ne hz
  have h1' : ∀ᶠw : ℂ in 𝓝 z,1-w^L≠0:=
    (continuousAt_const.sub (continuousAt_id.pow L)).eventually_ne h1
  have he : (fun w : ℂ=>∑χ : AddChar (ZMod L) ℂ,(cycleSymbol (w*χ 1))⁻¹)=ᶠ[𝓝 z]
      (fun w : ℂ=>(L:ℂ)^2*(cycleSymbol (w^L))⁻¹):=
    (hz'.and h1').mono (fun w hw=>massless_character_resolvent_sum L w hw.1 hw.2)
  exact (div_left_inj' hz).mp ((hsum.congr_of_eventuallyEq he.symm).unique hexp)

lemma cycleEuler_second_character_sum (L : ℕ) [NeZero L] (z : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,((cycleSymbol (z*χ 1))⁻¹-6*(cycleSymbol (z*χ 1))⁻¹^2))=
      (L:ℂ)^4*((cycleSymbol (z^L))⁻¹-6*(cycleSymbol (z^L))⁻¹^2) := by
  have hχ (χ : AddChar (ZMod L) ℂ) :
      HasDerivAt (fun w : ℂ=>cycleEuler (w*χ 1))
        (((cycleSymbol (z*χ 1))⁻¹-6*(cycleSymbol (z*χ 1))⁻¹^2)/z) z := by
    have hq : z*χ 1≠0:=mul_ne_zero hz (χ.val_isUnit 1).ne_zero
    exact euler_comp_mul _ z (χ 1) _ hz (χ.val_isUnit 1).ne_zero
      (hasDerivAt_cycleEuler _ hq (cycleSymbol_ne_zero _ hq (one_sub_mul_char_ne_zero L z h1 χ)))
  have hsum:=HasDerivAt.fun_sum (u:=univ) (fun χ _=>hχ χ)
  rw [←sum_div] at hsum
  have hpow:=euler_comp_pow L cycleEuler z
    ((cycleSymbol (z^L))⁻¹-6*(cycleSymbol (z^L))⁻¹^2) hz
    (hasDerivAt_cycleEuler _ (pow_ne_zero L hz) (cycleSymbol_ne_zero _ (pow_ne_zero L hz) h1))
  have hexp : HasDerivAt (fun w : ℂ=>(L:ℂ)^3*cycleEuler (w^L))
      ((L:ℂ)^4*((cycleSymbol (z^L))⁻¹-6*(cycleSymbol (z^L))⁻¹^2)/z) z := by
    convert! hpow.const_mul ((L:ℂ)^3) using 1 <;> ring
  have hz' : ∀ᶠw : ℂ in 𝓝 z,w≠0:=continuousAt_id.eventually_ne hz
  have h1' : ∀ᶠw : ℂ in 𝓝 z,1-w^L≠0:=
    (continuousAt_const.sub (continuousAt_id.pow L)).eventually_ne h1
  have he : (fun w : ℂ=>∑χ : AddChar (ZMod L) ℂ,cycleEuler (w*χ 1))=ᶠ[𝓝 z]
      (fun w : ℂ=>(L:ℂ)^3*cycleEuler (w^L)):=
    (hz'.and h1').mono (fun w hw=>cycleEuler_character_sum L w hw.1 hw.2)
  exact (div_left_inj' hz).mp ((hsum.congr_of_eventuallyEq he.symm).unique hexp)

/-- Exact second massless time-alias moment. -/
theorem massless_character_resolvent_square_sum (L : ℕ) [NeZero L] (z : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(cycleSymbol (z*χ 1))⁻¹^2)=
      (L:ℂ)^4*(cycleSymbol (z^L))⁻¹^2+
        ((L:ℂ)^2-(L:ℂ)^4)/6*(cycleSymbol (z^L))⁻¹ := by
  have h:=cycleEuler_second_character_sum L z hz h1
  rw [sum_sub_distrib,←mul_sum,massless_character_resolvent_sum L z hz h1] at h
  linear_combination -(1/6:ℂ)*h

def cycleMean (L : ℕ) (z : ℂ) : ℂ:=(L:ℂ)⁻¹*∑j ∈ range L,z^j

def cycleAliasWeight (L : ℕ) (z : ℂ) (χ : AddChar (ZMod L) ℂ) : ℂ:=
  cycleSymbol (z^L)/((L:ℂ)^2*cycleSymbol (z*χ 1))

lemma cycleSymbol_factor (z : ℂ) (hz : z≠0) :
    (1-z)*(1-z⁻¹)=cycleSymbol z := by
  unfold cycleSymbol
  field_simp [hz]
  ring

lemma cycleMean_eq_div (L : ℕ) [NeZero L] (z : ℂ) (hz : 1-z≠0) :
    cycleMean L z=(1-z^L)/((L:ℂ)*(1-z)) := by
  have he : (∑j ∈ range L,z^j)=(1-z^L)/(1-z):=
    (eq_div_iff hz).mpr (geom_sum_mul_neg z L)
  unfold cycleMean
  rw [he]
  field_simp [hz,(Nat.cast_ne_zero.mpr (NeZero.ne L) : (L:ℂ)≠0)]

/-- The actual geometric averaging filter has the displayed Laurent weight. -/
lemma cycleMean_inverse_product (L : ℕ) [NeZero L] (z : ℂ) (hz : z≠0) (h1 : 1-z≠0) :
    cycleMean L z*cycleMean L z⁻¹=cycleSymbol (z^L)/((L:ℂ)^2*cycleSymbol z) := by
  have hi : 1-z⁻¹=-(1-z)/z := by field_simp [hz];ring
  have h1i : 1-z⁻¹≠0:=by rw [hi];exact div_ne_zero (neg_ne_zero.mpr h1) hz
  rw [cycleMean_eq_div L z h1,cycleMean_eq_div L z⁻¹ h1i,div_mul_div_comm,inv_pow]
  rw [cycleSymbol_factor _ (pow_ne_zero L hz)]
  congr 1
  rw [←cycleSymbol_factor z hz]
  ring

lemma cycleAliasWeight_sum (L : ℕ) [NeZero L] (z : ℂ) (hz : z≠0) (h1 : 1-z^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,cycleAliasWeight L z χ)=1 := by
  have he (χ : AddChar (ZMod L) ℂ) : cycleAliasWeight L z χ=
      (cycleSymbol (z^L)/(L:ℂ)^2)*(cycleSymbol (z*χ 1))⁻¹ := by
    unfold cycleAliasWeight
    ring
  simp_rw [he]
  rw [←mul_sum,massless_character_resolvent_sum L z hz h1]
  field_simp [cycleSymbol_ne_zero _ (pow_ne_zero L hz) h1,
    (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L:ℂ)≠0)]

/-- Exact one-weight time-alias contraction for the scalar massive inverse. -/
theorem weighted_character_resolvent_sum (L : ℕ) [NeZero L] (z a : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) (ha : a≠0)
    (hden : ∀χ : AddChar (ZMod L) ℂ,a+cycleSymbol (z*χ 1)≠0) :
    (∑χ : AddChar (ZMod L) ℂ,cycleAliasWeight L z χ*(a+cycleSymbol (z*χ 1))⁻¹)=
      a⁻¹-cycleSymbol (z^L)/(a*(L:ℂ)^2)*
        (∑χ : AddChar (ZMod L) ℂ,(a+cycleSymbol (z*χ 1))⁻¹) := by
  have hL : (L:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne L)
  have he (χ : AddChar (ZMod L) ℂ) :
      cycleAliasWeight L z χ*(a+cycleSymbol (z*χ 1))⁻¹=
        cycleSymbol (z^L)/(a*(L:ℂ)^2)*
          ((cycleSymbol (z*χ 1))⁻¹-(a+cycleSymbol (z*χ 1))⁻¹) := by
    have hq : z*χ 1≠0:=mul_ne_zero hz (χ.val_isUnit 1).ne_zero
    have hl:=cycleSymbol_ne_zero _ hq (one_sub_mul_char_ne_zero L z h1 χ)
    unfold cycleAliasWeight
    field_simp [hL,ha,hl,hden χ]
    ring
  simp_rw [he]
  rw [←mul_sum,sum_sub_distrib,massless_character_resolvent_sum L z hz h1]
  field_simp [hL,ha,cycleSymbol_ne_zero _ (pow_ne_zero L hz) h1]

/-- Exact squared-weight time-alias contraction, retaining every contact. -/
theorem square_weighted_character_resolvent_sum (L : ℕ) [NeZero L] (z a : ℂ)
    (hz : z≠0) (h1 : 1-z^L≠0) (ha : a≠0)
    (hden : ∀χ : AddChar (ZMod L) ℂ,a+cycleSymbol (z*χ 1)≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(cycleAliasWeight L z χ)^2*(a+cycleSymbol (z*χ 1))⁻¹)=
      a⁻¹-cycleSymbol (z^L)*(((L:ℂ)^2-1)/(6*a*(L:ℂ)^2)+1/(a^2*(L:ℂ)^2))+
        (cycleSymbol (z^L))^2/(a^2*(L:ℂ)^4)*
          (∑χ : AddChar (ZMod L) ℂ,(a+cycleSymbol (z*χ 1))⁻¹) := by
  have hL : (L:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne L)
  have he (χ : AddChar (ZMod L) ℂ) :
      (cycleAliasWeight L z χ)^2*(a+cycleSymbol (z*χ 1))⁻¹=
        (cycleSymbol (z^L))^2/(L:ℂ)^4*
          (a⁻¹*(cycleSymbol (z*χ 1))⁻¹^2-a⁻¹^2*(cycleSymbol (z*χ 1))⁻¹+
            a⁻¹^2*(a+cycleSymbol (z*χ 1))⁻¹) := by
    have hq : z*χ 1≠0:=mul_ne_zero hz (χ.val_isUnit 1).ne_zero
    have hl:=cycleSymbol_ne_zero _ hq (one_sub_mul_char_ne_zero L z h1 χ)
    unfold cycleAliasWeight
    field_simp [hL,ha,hl,hden χ]
    ring
  simp_rw [he]
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
    massless_character_resolvent_sum L z hz h1,massless_character_resolvent_square_sum L z hz h1]
  field_simp [hL,ha,cycleSymbol_ne_zero _ (pow_ne_zero L hz) h1]
  ring

lemma geom_sum_even_odd (L : ℕ) (z : ℂ) :
    (∑j ∈ range (2*L),z^j)=(1+z)*∑j ∈ range L,(z^2)^j := by
  induction L with
  | zero=>simp only [mul_zero,range_zero,sum_empty,mul_zero]
  | succ L ih=>
    rw [show 2*(L+1)=2*L+1+1 by omega]
    rw [sum_range_succ,sum_range_succ,ih,sum_range_succ,pow_succ z (2*L),pow_mul z 2 L]
    ring

lemma cycleMean_one (z : ℂ) : cycleMean 1 z=1 := by norm_num [cycleMean]

lemma cycleMean_two (z : ℂ) : cycleMean 2 z=(1+z)/2 := by
  norm_num [cycleMean,sum_range_succ]
  ring

/-- Exact composition of two geometric averaging scales, including zero modes. -/
lemma cycleMean_double (L : ℕ) [NeZero L] (z : ℂ) :
    cycleMean (2*L) z=cycleMean L (z^2)*cycleMean 2 z := by
  have hL : (L:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [cycleMean_two]
  unfold cycleMean
  rw [geom_sum_even_odd L z]
  push_cast
  field_simp [hL]

def characterRootEquiv (L : ℕ) [NeZero L] :
    AddChar (ZMod L) ℂ ≃ {z : ℂ // z^L=1}:=
  Equiv.ofBijective (fun χ=>⟨χ 1,character_one_period L χ⟩) ⟨
    fun χ ψ h=>character_one_injective L (congrArg Subtype.val h),by
      rintro ⟨z,hz⟩
      have hm : z∈univ.image (fun χ : AddChar (ZMod L) ℂ=>χ 1) := by
        rw [character_one_image]
        exact (Polynomial.mem_nthRootsFinset (NeZero.pos L) 1).mpr hz
      obtain ⟨χ,_,he⟩:=mem_image.mp hm
      exact ⟨χ,Subtype.ext he⟩⟩

lemma characterRootEquiv_symm_apply (L : ℕ) [NeZero L] (z : ℂ) (hz : z^L=1) :
    ((characterRootEquiv L).symm ⟨z,hz⟩) 1=z :=
  congrArg Subtype.val ((characterRootEquiv L).apply_symm_apply ⟨z,hz⟩)


lemma star_cycleMean (L : ℕ) (z : ℂ) : star (cycleMean L z)=cycleMean L (star z) := by
  simp only [cycleMean,star_mul,star_inv₀,star_natCast,star_sum,star_pow]
  ring

lemma unit_cycleMean_product (L : ℕ) [NeZero L] (z : ℂ)
    (hz : ‖z‖=1) (h1 : 1-z≠0) :
    cycleMean L z*star (cycleMean L z)=cycleSymbol (z^L)/((L:ℂ)^2*cycleSymbol z) := by
  have hi : star z=z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hn : z≠0:=by intro h;simpa [h] using hz
  rw [star_cycleMean,hi]
  exact cycleMean_inverse_product L z hn h1

lemma unit_gradient_square (z : ℂ) (hz : ‖z‖=1) :
    star (z-1)*(z-1)=cycleSymbol z := by
  have hi : star z=z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hn : z≠0:=by intro h;simpa [h] using hz
  rw [star_sub,star_one,hi]
  unfold cycleSymbol
  field_simp [hn]
  ring


lemma unit_cycleMean_aliasWeight (L : ℕ) [NeZero L] (z : ℂ)
    (hz : ‖z‖=1) (h1 : 1-z^L≠0) (χ : AddChar (ZMod L) ℂ) :
    cycleMean L (z*χ 1)*star (cycleMean L (z*χ 1))=cycleAliasWeight L z χ := by
  have hq : ‖z*χ 1‖=1:=by rw [norm_mul,hz,AddChar.norm_apply,one_mul]
  rw [unit_cycleMean_product L _ hq (one_sub_mul_char_ne_zero L z h1 χ)]
  rw [mul_pow,character_one_period,mul_one]
  rfl


def cycleCos (z : ℂ) : ℂ:=(z+z⁻¹)/2

def cyclePole (L : ℕ) (r : ℂ) : ℂ:=((r^L)+(r^L)⁻¹)/2

def cyclePoleAmplitude (L : ℕ) (r : ℂ) : ℂ:=((r^L)-(r^L)⁻¹)/(r-r⁻¹)

lemma resolvent_pole_rational (r R h n : ℂ) (hr : r≠0) (hR : R≠0) (hh : h≠0)
    (h2 : 1-r^2≠0) (hp : 1-R*h≠0) (hm : 1-R/h≠0) :
    r/(1-r^2)*(n/(1-R*h)+n/(1-R/h)-n)=
      n*((R-R⁻¹)/(r-r⁻¹))/(R+R⁻¹-h-h⁻¹) := by
  have hrr : r-r⁻¹=-(1-r^2)/r := by field_simp [hr];ring
  have hd : R+R⁻¹-h-h⁻¹=(1-R*h)*(1-R/h)/R := by field_simp [hR,hh];ring
  have hm' : h-R≠0 := by
    intro he
    apply hm
    rw [←sub_eq_zero.mp he,div_self hh,sub_self]
  rw [hrr,hd]
  field_simp [hr,hR,hh,h2,hp,hm,hm']
  ring

/-- The massive cyclic sum is a single real-pole resolvent on unit phases.
The identity itself is algebraic and applies to the displayed complex domain. -/
theorem massive_character_resolvent_pole (L : ℕ) [NeZero L] (r z : ℂ)
    (hr : r≠0) (hz : z≠0) (h2 : 1-r^2≠0)
    (hp : 1-(r*z)^L≠0) (hm : 1-(r/z)^L≠0) :
    (∑χ : AddChar (ZMod L) ℂ,(r+r⁻¹-2+cycleSymbol (z*χ 1))⁻¹)=
      (L:ℂ)*cyclePoleAmplitude L r/(2*(cyclePole L r-cycleCos (z^L))) := by
  have he (χ : AddChar (ZMod L) ℂ) : r+r⁻¹-2+cycleSymbol (z*χ 1)=
      r+r⁻¹-z*χ 1-(z*χ 1)⁻¹ := by unfold cycleSymbol;ring
  simp_rw [he]
  rw [massive_character_resolvent_sum L r z hr hz h2 hp hm]
  simp only [mul_pow,div_pow] at hp hm ⊢
  have ht : 2*(cyclePole L r-cycleCos (z^L))=
      r^L+(r^L)⁻¹-z^L-(z^L)⁻¹ := by unfold cyclePole cycleCos;ring
  rw [ht]
  exact resolvent_pole_rational r (r^L) (z^L) (L:ℂ) hr (pow_ne_zero L hr)
    (pow_ne_zero L hz) h2 hp hm

lemma unit_cycleSymbol_eq_norm (z : ℂ) (hz : ‖z‖=1) :
    cycleSymbol z=(‖z-1‖^2:ℝ) := by
  rw [←unit_gradient_square z hz]
  exact (Complex.normSq_eq_conj_mul_self (z:=z-1)).symm.trans
    (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq (z-1)))

def massRadius (a : ℝ) : ℝ:=((a+2)-Real.sqrt (a^2+4*a))/2

lemma massRadius_pos (a : ℝ) (ha : 0<a) : 0<massRadius a := by
  have hs:=Real.sqrt_nonneg (a^2+4*a)
  have he:=Real.sq_sqrt (show 0≤a^2+4*a by positivity)
  unfold massRadius
  nlinarith

lemma massRadius_lt_one (a : ℝ) (ha : 0<a) : massRadius a<1 := by
  have hs:=Real.sqrt_nonneg (a^2+4*a)
  have he:=Real.sq_sqrt (show 0≤a^2+4*a by positivity)
  unfold massRadius
  nlinarith

lemma massRadius_quadratic (a : ℝ) (ha : 0<a) :
    (massRadius a)^2-(a+2)*massRadius a+1=0 := by
  have he:=Real.sq_sqrt (show 0≤a^2+4*a by positivity)
  unfold massRadius
  nlinarith

lemma massRadius_parameter (a : ℝ) (ha : 0<a) :
    massRadius a+(massRadius a)⁻¹-2=a := by
  have hr:=ne_of_gt (massRadius_pos a ha)
  have he:=massRadius_quadratic a ha
  field_simp [hr]
  nlinarith


lemma unit_power_one_sub_ne_zero (L : ℕ) [NeZero L] (r : ℝ) (z : ℂ)
    (hr : 0<r) (hr1 : r<1) (hz : ‖z‖=1) : 1-((r:ℂ)*z)^L≠0 := by
  have hn : ‖((r:ℂ)*z)^L‖<1 := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hz,mul_one]
    exact pow_lt_one₀ hr.le hr1 (NeZero.ne L)
  intro he
  have hp : ((r:ℂ)*z)^L=1:=(sub_eq_zero.mp he).symm
  rw [hp,norm_one] at hn
  exact lt_irrefl _ hn

lemma real_cyclePole_gt_one (L : ℕ) [NeZero L] (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    1<(r^L+(r^L)⁻¹)/2 := by
  have hp : 0<r^L:=pow_pos hr L
  have hl : r^L<1:=pow_lt_one₀ hr.le hr1 (NeZero.ne L)
  have hi : r^L*(r^L)⁻¹=1:=mul_inv_cancel₀ (ne_of_gt hp)
  have hs : 0<(1-r^L)^2:=sq_pos_of_pos (sub_pos.mpr hl)
  nlinarith

lemma real_cyclePoleAmplitude_pos (L : ℕ) [NeZero L] (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    0<(r^L-(r^L)⁻¹)/(r-r⁻¹) := by
  have hp : 0<r^L:=pow_pos hr L
  have hl : r^L<1:=pow_lt_one₀ hr.le hr1 (NeZero.ne L)
  have hi : r^L*(r^L)⁻¹=1:=mul_inv_cancel₀ (ne_of_gt hp)
  have hir : r*r⁻¹=1:=mul_inv_cancel₀ (ne_of_gt hr)
  have hn : r^L-(r^L)⁻¹<0:=by nlinarith [inv_pos.mpr hp]
  have hd : r-r⁻¹<0:=by nlinarith [inv_pos.mpr hr]
  exact div_pos_of_neg_of_neg hn hd

/-- Actual massive time-alias sum for every positive real mass and unit
background phase. The pole and its residue are explicit; no denominator
nonvanishing hypothesis is delegated to a caller. -/
theorem real_massive_character_resolvent_pole (L : ℕ) [NeZero L] (a : ℝ) (z : ℂ)
    (ha : 0<a) (hz : ‖z‖=1) :
    (∑χ : AddChar (ZMod L) ℂ,((a:ℂ)+cycleSymbol (z*χ 1))⁻¹)=
      (L:ℂ)*cyclePoleAmplitude L (massRadius a)/
        (2*(cyclePole L (massRadius a)-cycleCos (z^L))) := by
  have hr:=massRadius_pos a ha
  have hr1:=massRadius_lt_one a ha
  have hn : (massRadius a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hzn : z≠0:=by intro h;simpa [h] using hz
  have h2 : 1-(massRadius a:ℂ)^2≠0:=by
    simpa only [mul_one] using unit_power_one_sub_ne_zero 2 (massRadius a) 1 hr hr1 norm_one
  have hp:=unit_power_one_sub_ne_zero L (massRadius a) z hr hr1 hz
  have hm : 1-((massRadius a:ℂ)/z)^L≠0:=by
    simpa only [div_eq_mul_inv] using unit_power_one_sub_ne_zero L (massRadius a) z⁻¹ hr hr1
      (by rw [norm_inv,hz,inv_one])
  have he : (massRadius a:ℂ)+(massRadius a:ℂ)⁻¹-2=(a:ℂ):=by
    exact_mod_cast massRadius_parameter a ha
  simpa only [he] using massive_character_resolvent_pole L (massRadius a) z hn hzn h2 hp hm


lemma cycleSymbol_eq_cos (z : ℂ) : cycleSymbol z=2*(1-cycleCos z) := by
  unfold cycleSymbol cycleCos
  ring

lemma unit_cycleCos_eq_re (z : ℂ) (hz : ‖z‖=1) : cycleCos z=(z.re:ℂ) := by
  have hi : z⁻¹=star z:=Complex.inv_eq_conj hz
  rw [cycleCos,hi]
  apply Complex.ext <;> simp

lemma unit_cycleCos_le_one (z : ℂ) (hz : ‖z‖=1) : cycleCos z≤1 := by
  rw [unit_cycleCos_eq_re z hz]
  exact Complex.real_le_real.mpr (by simpa only [hz] using Complex.re_le_norm z)

lemma cyclePole_ofReal (L : ℕ) (r : ℝ) :
    cyclePole L (r:ℂ)=((r^L+(r^L)⁻¹)/2:ℝ) := by
  unfold cyclePole
  push_cast
  rfl

lemma cyclePoleAmplitude_ofReal (L : ℕ) (r : ℝ) :
    cyclePoleAmplitude L (r:ℂ)=((r^L-(r^L)⁻¹)/(r-r⁻¹):ℝ) := by
  unfold cyclePoleAmplitude
  push_cast
  rfl

lemma cyclePole_gt_one (L : ℕ) [NeZero L] (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    1<cyclePole L (r:ℂ) := by
  rw [cyclePole_ofReal]
  exact Complex.real_lt_real.mpr (real_cyclePole_gt_one L r hr hr1)

lemma cyclePoleAmplitude_pos (L : ℕ) [NeZero L] (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    0<cyclePoleAmplitude L (r:ℂ) := by
  rw [cyclePoleAmplitude_ofReal]
  exact Complex.zero_lt_real.mpr (real_cyclePoleAmplitude_pos L r hr hr1)

lemma unit_mass_pole_den_pos (L : ℕ) [NeZero L] (a : ℝ) (z : ℂ)
    (ha : 0<a) (hz : ‖z‖=1) :
    0<cyclePole L (massRadius a)-cycleCos (z^L) :=
  sub_pos.mpr (lt_of_le_of_lt
    (unit_cycleCos_le_one _ (by rw [norm_pow,hz,one_pow]))
    (cyclePole_gt_one L _ (massRadius_pos a ha) (massRadius_lt_one a ha)))

lemma spatial_resolvent_split (L w c ai a U T X : ℂ)
    (hL : L≠0) (hai : ai≠0) (ha : a≠0) (hT : T-X≠0) :
    L⁻¹^2*w*(c/(L^2*ai))*(a⁻¹-(2*(1-X))/(a*L^2)*(L*U/(2*(T-X))))=
      w*(c/(L^2*ai))*(a⁻¹-U/(a*L))/L^2+
        (w*U*(T-1)/(a^2*L^5))/(T-X)*(a*c/ai) := by
  field_simp [hL,hai,ha,hT]
  ring

lemma time_resolvent_split (L w a U T X : ℂ)
    (hL : L≠0) (ha : a≠0) (hX : 1-X≠0) (hT : T-X≠0) :
    L⁻¹^2*w*(a⁻¹-(2*(1-X))*((L^2-1)/(6*a*L^2)+1/(a^2*L^2))+
      (2*(1-X))^2/(a^2*L^4)*(L*U/(2*(T-X))))/(2*(1-X))=
      (w/(2*a*L^2))/(1-X)+
        w*(-(L^2-1)/(6*a*L^4)-1/(a^2*L^4)+U/(a^2*L^5))-
        (w*U*(T-1)/(a^2*L^5))/(T-X) := by
  field_simp [hL,ha,hX,hT]
  ring

lemma unit_phase_ne_zero {z : ℂ} (hz : ‖z‖=1) : z≠0 := by intro h;simpa [h] using hz


lemma unit_cycleSymbol_pos {z : ℂ} (hz : ‖z‖=1) (h1 : 1-z≠0) : 0<cycleSymbol z := by
  rw [unit_cycleSymbol_eq_norm z hz]
  apply Complex.zero_lt_real.mpr
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  exact h1 (by rw [sub_eq_zero.mp he,sub_self])

lemma cycleAliasWeight_pos (L : ℕ) [NeZero L] (z : ℂ) (hz : ‖z‖=1)
    (h1 : 1-z^L≠0) (χ : AddChar (ZMod L) ℂ) : 0<cycleAliasWeight L z χ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast (NeZero.pos L)
  apply div_pos
  · exact unit_cycleSymbol_pos (by rw [norm_pow,hz,one_pow]) h1
  · exact mul_pos (pow_pos hL 2)
      (unit_cycleSymbol_pos (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])
        (one_sub_mul_char_ne_zero L z h1 χ))


lemma norm_unit_pow_sub_one (z : ℂ) (hz : ‖z‖=1) :
    ∀L : ℕ,‖z^L-1‖≤(L:ℝ)*‖z-1‖ := by
  intro L
  induction L with
  | zero=>simp
  | succ L ih=>
    have he : z^(L+1)-1=z*(z^L-1)+(z-1) := by rw [pow_succ];ring
    rw [he]
    calc
      _≤‖z*(z^L-1)‖+‖z-1‖:=norm_add_le _ _
      _=‖z^L-1‖+‖z-1‖:=by rw [norm_mul,hz,one_mul]
      _≤(L:ℝ)*‖z-1‖+‖z-1‖:=add_le_add ih le_rfl
      _=((L+1:ℕ):ℝ)*‖z-1‖:=by push_cast;ring

lemma unit_phase_power_square_le (L : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖z^L-1‖^2≤(L:ℝ)^2*‖z-1‖^2 := by
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_unit_pow_sub_one z hz L) 2
  simpa only [mul_pow] using h


lemma cyclicAliasWeight_total {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) [NeZero L] (z : ι → ℂ)
    (hz : ∀μ,z μ≠0) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (∑ξ : ι → AddChar (ZMod L) ℂ,∏μ : ι,cycleAliasWeight L (z μ) (ξ μ))=1 := by
  rw [←Fintype.prod_sum (fun μ χ=>cycleAliasWeight L (z μ) χ)]
  simp_rw [cycleAliasWeight_sum L _ (hz _) (hgeneric _)]
  exact prod_const_one

lemma cycleAliasWeight_le_one (L : ℕ) [NeZero L] (z : ℂ) (hz : ‖z‖=1)
    (h1 : 1-z^L≠0) (χ : AddChar (ZMod L) ℂ) : cycleAliasWeight L z χ≤1 := by
  rw [←cycleAliasWeight_sum L z (unit_phase_ne_zero hz) h1]
  exact single_le_sum (fun ψ _=>(cycleAliasWeight_pos L z hz h1 ψ).le) (mem_univ χ)


def threePointWeight (t : ℂ) (R : ℝ) : ℂ:=
  (t+(R:ℂ))⁻¹+2*(R:ℂ)*(t-1/2)⁻¹-(1+2*(R:ℂ))*t⁻¹

lemma real_threePointWeight_nonneg (t R : ℝ) (ht : 1≤t) (hR : 0≤R) :
    0≤(t+R)⁻¹+2*R*(t-1/2)⁻¹-(1+2*R)*t⁻¹ := by
  have hp : 0<t:=by linarith
  have hm : 0<t-1/2:=by linarith
  have hplus : 0<t+R:=add_pos_of_pos_of_nonneg hp hR
  have he : (t+R)⁻¹+2*R*(t-1/2)⁻¹-(1+2*R)*t⁻¹=
      R*(R+1/2)/(t*(t-1/2)*(t+R)) := by
    have hm2 : -1+t*2≠0:=by linarith
    field_simp [ne_of_gt hp,ne_of_gt hm,ne_of_gt hplus,hm2] <;>
      ring_nf <;> field_simp [hm2] <;> ring
  rw [he]
  exact div_nonneg (mul_nonneg hR (by linarith)) (mul_nonneg (mul_nonneg hp.le hm.le) hplus.le)

lemma threePointWeight_nonneg (t : ℂ) (R : ℝ) (ht : 1≤t) (hR : 0≤R) :
    0≤threePointWeight t R := by
  have he : t=(t.re:ℂ):=Complex.eq_re_of_ofReal_le ht
  have htre : 1≤t.re:=by simpa only [Complex.one_re] using ht.1
  rw [threePointWeight,he]
  have h:=Complex.zero_le_real.mpr (real_threePointWeight_nonneg t.re R htre hR)
  convert! h using 1 <;> push_cast <;> norm_num


lemma exists_unit_root_cos (L : ℕ) [NeZero L] (x : ℝ) (hx : -1≤x) (hx1 : x<1) :
    ∃z : ℂ,‖z‖=1 ∧ cycleCos (z^L)=(x:ℂ) ∧ 1-z^L≠0 := by
  let q : ℂ:=⟨x,Real.sqrt (1-x^2)⟩
  have hsq : 0≤1-x^2:=by nlinarith
  have hqnorm : ‖q‖=1 := by
    have hn : ‖q‖^2=1:=by
      rw [←Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_apply]
      change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2)=1
      nlinarith [Real.sq_sqrt hsq]
    nlinarith [norm_nonneg q]
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq q (NeZero.pos L)
  have hznorm : ‖z‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne L)).mp
    rw [←norm_pow,hz,hqnorm]
  refine ⟨z,hznorm,?_,?_⟩
  · rw [hz,unit_cycleCos_eq_re q hqnorm]
  · intro he
    have hreal:=congrArg Complex.re (sub_eq_zero.mp he)
    rw [hz] at hreal
    change 1=x at hreal
    linarith


lemma unit_cycleCos_ge_neg_one (z : ℂ) (hz : ‖z‖=1) : -1≤cycleCos z := by
  rw [unit_cycleCos_eq_re z hz]
  have h : -1≤z.re:=by
    have he:=Complex.abs_re_le_norm z
    rw [hz] at he
    exact neg_le_of_abs_le he
  exact_mod_cast h


lemma resolvent_mono_below_one (t : ℂ) (ht : 1≤t) (x y : ℝ) (hxy : x≤y) (hy : y<1) :
    (t-(x:ℂ))⁻¹≤(t-(y:ℂ))⁻¹ := by
  have he : t=(t.re:ℂ):=Complex.eq_re_of_ofReal_le ht
  have htre : 1≤t.re:=by simpa only [Complex.one_re] using ht.1
  have h : (t.re-x)⁻¹≤(t.re-y)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0<t.re-y by linarith) (show t.re-y≤t.re-x by linarith)
  rw [he]
  exact_mod_cast h


end Mettapedia.ProbabilityTheory.GaussianCyclicElimination
