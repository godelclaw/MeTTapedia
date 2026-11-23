/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonIncomingSourceMinimum

/-!
# Ordered path variance of the incoming alignment source

The two-step center is a weighted sum of unit quaternion words, with both
ordered paths and both current link factors in each word. Its Hessian at
alignment is the variance of the first derivatives of those same words.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical Quaternion Topology InnerProductSpace ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingAlignmentTangent

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedLinearization (quaternion_inv_star walkSum)
open WilsonIncomingGaugeMoments WilsonIncomingGaugeResponse
open WilsonKernelGaugeOrbit (cutLinks)

variable {n : ℕ}

private def pathRow (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (p : PathIndex) (g : SU2) : SU2 :=
  if l.1=x then path X l p*g*(U l)⁻¹ else (path X l p)⁻¹*g*U l

abbrev TwoStepIndex (n : ℕ) := Σ _ : Link 4 n, Link 4 n × (PathIndex × PathIndex)

def twoStepPaths (x : Site 4 n) : Finset (TwoStepIndex n) :=
  (cutLinks {x}).sigma fun l=>cutLinks {oppositeEndpoint x l} ×ˢ univ

def twoStepWord (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n))
    (p : TwoStepIndex n) : SU2 :=
  pathRow x p.1 U X p.2.2.1
    (pathRow (oppositeEndpoint x p.1) p.2.1 U X p.2.2.2 1)

lemma card_twoStepPaths (x : Site 4 n) : (twoStepPaths x).card=16384 := by
  have hs (y : Site 4 n) : (cutLinks {y}).card=8 := by exact_mod_cast star_card y
  simp only [twoStepPaths,card_sigma,card_product,hs,card_univ,Fintype.card_prod,
    show Fintype.card PathIndex=16 by
      norm_num [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin],
    sum_const,nsmul_eq_mul]
  norm_num

private lemma endpointRow_sum_smul {ι : Type*} (x : Site 4 n)
    (l : Link 4 n) (U : Field n) (X : Field (doubleIndex n))
    (A : Finset ι) (a : ℝ) (f : ι → ℍ) :
    endpointRow x l U X (a • ∑i∈A,f i)=
      a • ∑i∈A,endpointRow x l U X (f i) := by
  by_cases hl : l.1=x <;>
    simp only [endpointRow,hl,ite_true,ite_false,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul]

private lemma endpointRow_eq_path_sum (x : Site 4 n)
    (l : Link 4 n) (U : Field n) (X : Field (doubleIndex n)) (g : SU2) :
    endpointRow x l U X (quaternion g)=
      (1/16:ℝ) • ∑p,quaternion (pathRow x l U X p g) := by
  by_cases hl : l.1=x
  · simp only [endpointRow,pathRow,hl,ite_true,mean,quaternion_mul,
      smul_mul_assoc,sum_mul]
  · simp only [endpointRow,pathRow,hl,ite_false,mean,quaternion_mul,
      quaternion_inv_star,Quaternion.star_smul,star_sum,
      smul_mul_assoc,sum_mul]

/-- Both path averages enter the exact two-step center before taking its norm. -/
theorem neighborCenter_eq_sum_words (x : Site 4 n)
    (U : Field n) (X : Field (doubleIndex n)) :
    neighborCenter x U X=(1/2048:ℝ) • ∑p∈twoStepPaths x,quaternion (twoStepWord x U X p) := by
  classical
  have hcenter (y : Site 4 n) :
      center y U X = ∑l∈cutLinks {y},(1/16:ℝ) •
        ∑q,quaternion (pathRow y l U X q 1) := by
    rw [center_eq_sum_rows]
    apply sum_congr rfl
    intro l hl
    rw [←endpointRow_one y l U X hl,←quaternion_one,endpointRow_eq_path_sum]
  unfold neighborCenter
  simp_rw [hcenter,endpointRow_sum_smul,endpointRow_eq_path_sum]
  simp only [twoStepPaths,sum_sigma,sum_product,Fintype.sum_prod_type,twoStepWord,
    ←smul_sum,smul_smul]
  norm_num
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  exact sum_comm

private lemma contDiff_pathRow (U : ℝ → Field n) (X : ℝ → Field (doubleIndex n))
    (hU : ∀l,ContDiff ℝ 2 (fun t=>quaternion (U t l)))
    (hX : ∀l,ContDiff ℝ 2 (fun t=>quaternion (X t l)))
    (x : Site 4 n) (l : Link 4 n) (p : PathIndex)
    (g : ℝ → SU2) (hg : ContDiff ℝ 2 (fun t=>quaternion (g t))) :
    ContDiff ℝ 2 (fun t=>quaternion (pathRow x l (U t) (X t) p (g t))) := by
  have hp := contDiff_path X hX l p
  have hsU : ContDiff ℝ 2 (fun t=>star (quaternion (U t l))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU l)
  have hsP : ContDiff ℝ 2 (fun t=>star (quaternion (path (X t) l p))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hp
  by_cases hl : l.1=x
  · simpa only [pathRow,hl,ite_true,quaternion_mul,quaternion_inv_star] using
      (hp.mul hg).mul hsU
  · simpa only [pathRow,hl,ite_false,quaternion_mul,quaternion_inv_star] using
      (hsP.mul hg).mul (hU l)

lemma contDiff_twoStepWord (x : Site 4 n) (U : ℝ → Field n)
    (X : ℝ → Field (doubleIndex n))
    (hU : ∀l,ContDiff ℝ 2 (fun t=>quaternion (U t l)))
    (hX : ∀l,ContDiff ℝ 2 (fun t=>quaternion (X t l))) (p : TwoStepIndex n) :
    ContDiff ℝ 2 (fun t=>quaternion (twoStepWord x (U t) (X t) p)) :=
  contDiff_pathRow U X hU hX x p.1 p.2.2.1 _
    (contDiff_pathRow U X hU hX (oppositeEndpoint x p.1) p.2.1 p.2.2.2 _ contDiff_const)

lemma twoStepWord_aligned (x : Site 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (ha : ∀l p,path X l p=U l) (p : TwoStepIndex n) :
    twoStepWord x U X p=1 := by
  simp only [twoStepWord,pathRow,ha,mul_one,mul_inv_cancel,inv_mul_cancel,ite_self]

/-- Mean derivative of the ordered quaternion words. -/
def meanWordJet (x : Site 4 n) (v : TwoStepIndex n → ℍ) : ℍ :=
  (1/16384:ℝ) • ∑p∈twoStepPaths x, v p

lemma wordJet_variance (x : Site 4 n) (v : TwoStepIndex n → ℍ) :
    (1/2048:ℝ) * ∑p∈twoStepPaths x, ‖v p-meanWordJet x v‖^2 =
      (1/2048:ℝ) * (∑p∈twoStepPaths x, ‖v p‖^2) - 8*‖meanWordJet x v‖^2 := by
  let m := meanWordJet x v
  have hm : (∑p∈twoStepPaths x,v p) = (16384:ℝ) • m := by
    simp only [m,meanWordJet,smul_smul]
    norm_num
  have he : (∑p∈twoStepPaths x, ⟪v p,m⟫_ℝ) = 16384*‖m‖^2 := by
    rw [←sum_inner,hm,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change (1/2048:ℝ) * ∑p∈twoStepPaths x,‖v p-m‖^2 = _
  simp only [norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,←mul_sum,he,sum_const,
    card_twoStepPaths,nsmul_eq_mul]
  change (1/2048:ℝ)*((∑p∈twoStepPaths x,‖v p‖^2)-
    2*(16384*‖m‖^2)+ (16384:ℝ)*‖m‖^2) = _
  change _ = (1/2048:ℝ)*(∑p∈twoStepPaths x,‖v p‖^2)-8*‖m‖^2
  ring

/-- At aligned paths the true two-step deficit Hessian is the variance
of the ordered word jets. This holds for curved rays through any
aligned background, with a fixed orientation for each incident link. -/
theorem hasDerivAt_neighborDeficit_deriv_aligned (x : Site 4 n)
    (U : ℝ → Field n) (X : ℝ → Field (doubleIndex n))
    (hU : ∀l,ContDiff ℝ 2 (fun t=>quaternion (U t l)))
    (hX : ∀l,ContDiff ℝ 2 (fun t=>quaternion (X t l)))
    (ha : ∀l p,path (X 0) l p=U 0 l) :
    let v := fun p=>deriv (fun t=>quaternion (twoStepWord x (U t) (X t) p)) 0
    HasDerivAt (deriv (fun t=>neighborDeficit x (U t) (X t)))
      ((1/2048:ℝ) * ∑p∈twoStepPaths x, ‖v p-meanWordJet x v‖^2) 0 := by
  dsimp only
  let P (p : TwoStepIndex n) (t : ℝ) := quaternion (twoStepWord x (U t) (X t) p)
  let M (t : ℝ) := meanWordJet x (fun p=>P p t)
  have hP (p) : ContDiff ℝ 2 (P p) := contDiff_twoStepWord x U X hU hX p
  have h0 (p) : P p 0=1 := by simp [P,twoStepWord_aligned x (U 0) (X 0) ha]
  have hunit (p) (t : ℝ) : ‖P p t‖=1 := norm_quaternion _
  have hM : ContDiff ℝ 2 M :=
    (ContDiff.sum (fun p (_ : p∈twoStepPaths x)=>hP p)).const_smul _
  have hMd (t : ℝ) : deriv M t=meanWordJet x (fun p=>deriv (P p) t) :=
    ((HasDerivAt.fun_sum (fun p (_ : p∈twoStepPaths x)=>
      ((hP p).differentiable (by norm_num)).differentiableAt.hasDerivAt)).const_smul
        (1/16384:ℝ)).deriv
  have hM0 : M 0=1 := by
    simp only [M,meanWordJet,h0,sum_const,card_twoStepPaths,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  have hre : (deriv M 0).re=0 := by
    rw [hMd]
    change realCLM ((1/16384:ℝ) • ∑p∈twoStepPaths x,deriv (P p) 0)=0
    rw [map_smul,map_sum]
    simp only [realCLM_apply,unit_curve_tangent_re ((hP _).differentiable (by norm_num))
      (hunit _) (h0 _),sum_const_zero,smul_zero]
  have hMdd : deriv (deriv M) 0=meanWordJet x (fun p=>deriv (deriv (P p)) 0) := by
    rw [funext hMd]
    exact ((HasDerivAt.fun_sum (fun p (_ : p∈twoStepPaths x)=>
      (hP p).differentiable_deriv_two.differentiableAt.hasDerivAt)).const_smul
        (1/16384:ℝ)).deriv
  have hredd : (deriv (deriv M) 0).re=
      -(1/16384:ℝ)*∑p∈twoStepPaths x,‖deriv (P p) 0‖^2 := by
    rw [hMdd]
    change realCLM ((1/16384:ℝ) • ∑p∈twoStepPaths x,deriv (deriv (P p)) 0)=_
    rw [map_smul,map_sum]
    simp only [realCLM_apply,unit_curve_accel (hP _) (hunit _) (h0 _),
      sum_neg_distrib,smul_eq_mul]
    ring
  have hcost (t : ℝ) : neighborDeficit x (U t) (X t)=8-8*‖M t‖ := by
    unfold neighborDeficit
    have hc : neighborCenter x (U t) (X t)=(8:ℝ) • M t := by
      rw [neighborCenter_eq_sum_words]
      simp only [M,meanWordJet,P,smul_smul]
      norm_num
    rw [hc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
  have h := (hasDerivAt_deriv_norm hM hM0 hre).const_mul (-8)
  rw [hMd,hredd] at h
  have he : -8*(‖meanWordJet x (fun p=>deriv (P p) 0)‖^2+
      (-(1/16384:ℝ))*∑p∈twoStepPaths x,‖deriv (P p) 0‖^2) =
      (1/2048:ℝ)*∑p∈twoStepPaths x,
        ‖deriv (P p) 0-meanWordJet x (fun q=>deriv (P q) 0)‖^2 := by
    rw [wordJet_variance]
    ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hM.continuous.continuousAt.eventually_ne
    (by rw [hM0]; exact one_ne_zero)] with t ht
  have hn := (hasDerivAt_norm
    ((hM.differentiable (by norm_num)).differentiableAt.hasDerivAt) ht)
  rw [funext hcost]
  calc
    _ = 0-8*(⟪M t,deriv M t⟫_ℝ/‖M t‖) :=
      ((hasDerivAt_const t (8:ℝ)).sub (hn.const_mul 8)).deriv
    _ = _ := by rw [hn.deriv]; ring

/-- The exact nonlinear source pays its directional slope by the deficit
and the local ordered path speeds. The estimate includes zero centers. -/
theorem neighborDeficit_deriv_sq_le (x : Site 4 n)
    (U : ℝ → Field n) (X : ℝ → Field (doubleIndex n))
    (hU : ∀l,ContDiff ℝ 2 (fun t=>quaternion (U t l)))
    (hX : ∀l,ContDiff ℝ 2 (fun t=>quaternion (X t l))) :
    (deriv (fun t=>neighborDeficit x (U t) (X t)) 0)^2 ≤
      2*neighborDeficit x (U 0) (X 0)*
        ((1/2048:ℝ)*∑p∈twoStepPaths x,
          ‖deriv (fun t=>quaternion (twoStepWord x (U t) (X t) p)) 0‖^2) := by
  let Q (t : ℝ) := neighborCenter x (U t) (X t)
  let P (p : TwoStepIndex n) (t : ℝ) := quaternion (twoStepWord x (U t) (X t) p)
  let v (p : TwoStepIndex n) := deriv (P p) 0
  have hP (p) : ContDiff ℝ 2 (P p) := contDiff_twoStepWord x U X hU hX p
  have hC (t : ℝ) : Q t=(1/2048:ℝ) • ∑p∈twoStepPaths x,P p t :=
    neighborCenter_eq_sum_words x _ _
  by_cases hz : Q 0=0
  · have hm : IsLocalMax (fun t=>neighborDeficit x (U t) (X t)) 0 := by
      filter_upwards [] with t
      change 8-‖Q t‖≤8-‖Q 0‖
      rw [hz,norm_zero,sub_zero]
      exact sub_le_self _ (norm_nonneg _)
    rw [hm.deriv_eq_zero, zero_pow (by decide : (2:ℕ)≠0)]
    positivity [neighborDeficit_nonneg x (U 0) (X 0)]
  · let r : ℍ := ‖Q 0‖⁻¹ • Q 0
    have hnorm : 0<‖Q 0‖ := norm_pos_iff.mpr hz
    have hr : ‖r‖=1 := by
      dsimp only [r]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hder (p) : HasDerivAt (P p) (v p) 0 :=
      ((hP p).differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hQd : HasDerivAt Q ((1/2048:ℝ) • ∑p∈twoStepPaths x,v p) 0 := by
      have he : Q = (1/2048:ℝ) • (fun t=>∑p∈twoStepPaths x,P p t) := funext hC
      rw [he]
      exact (HasDerivAt.fun_sum (fun p (_ : p∈twoStepPaths x)=>hder p)).const_smul (1/2048:ℝ)
    have horth (p) : ⟪P p 0,v p⟫_ℝ=0 := by
      have h := (hder p).norm_sq
      have he : (fun t=>‖P p t‖^2) = (fun _ : ℝ=>(1:ℝ)) :=
        funext (fun _=>by simp [P,norm_quaternion])
      rw [he] at h
      linarith only [h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))]
    have hsum : (∑p∈twoStepPaths x,P p 0) = (2048:ℝ) • Q 0 := by
      rw [hC,smul_smul]
      norm_num
    have hmass : (∑p∈twoStepPaths x,‖r-P p 0‖^2)=
        4096*neighborDeficit x (U 0) (X 0) := by
      have hi : (∑p∈twoStepPaths x,⟪r,P p 0⟫_ℝ)=2048*‖Q 0‖ := by
        rw [←inner_sum,hsum,real_inner_smul_right]
        suffices ⟪r,Q 0⟫_ℝ=‖Q 0‖ by rw [this]
        dsimp only [r]
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
        field_simp
      have hp (p : TwoStepIndex n) : ‖P p 0‖=1 := norm_quaternion _
      simp only [norm_sub_sq_real,hr,hp,one_pow,sum_sub_distrib,sum_add_distrib,
        ←mul_sum,hi,sum_const,card_twoStepPaths,nsmul_eq_mul,neighborDeficit]
      norm_num [← show Q 0=neighborCenter x (U 0) (X 0) from rfl]
      ring
    have hnormD := hasDerivAt_norm hQd hz
    have hd := ((hasDerivAt_const (0:ℝ) (8:ℝ)).sub hnormD).deriv
    change deriv (fun t=>neighborDeficit x (U t) (X t)) 0 =
      0-⟪Q 0,(1/2048:ℝ) • ∑p∈twoStepPaths x,v p⟫_ℝ/‖Q 0‖ at hd
    have hd' : deriv (fun t=>neighborDeficit x (U t) (X t)) 0=
        -(1/2048:ℝ)*(∑p∈twoStepPaths x,⟪r-P p 0,v p⟫_ℝ) := by
      rw [hd,real_inner_smul_right,inner_sum]
      simp only [inner_sub_left,horth,sub_zero,r,real_inner_smul_left,←mul_sum]
      ring
    let A := ∑p∈twoStepPaths x,‖r-P p 0‖*‖v p‖
    have hA : 0≤A := sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have habs : |∑p∈twoStepPaths x,⟪r-P p 0,v p⟫_ℝ|≤A :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _=>abs_real_inner_le_norm _ _))
    have hcs : A^2≤(∑p∈twoStepPaths x,‖r-P p 0‖^2)*
        (∑p∈twoStepPaths x,‖v p‖^2) := sum_mul_sq_le_sq_mul_sq _ _ _
    have hb := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    rw [sq_abs,hmass] at hb
    rw [hd',mul_pow]
    change (-(1/2048:ℝ))^2*(∑p∈twoStepPaths x,⟪r-P p 0,v p⟫_ℝ)^2≤_
    nlinarith only [hb]

private lemma walkSum_const_bound {d : ℕ} (a : ℝ) (z : Site 4 d)
    (ds : List (Fin 4)) :
    walkSum (fun _ : Link 4 d=>a) z ds=(ds.length:ℝ)*a := by
  induction ds generalizing z with
  | nil => simp [walkSum]
  | cons μ ds ih =>
    simp only [walkSum,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

private lemma pathBudget_const_le (l : Link 4 n) (p : PathIndex) {a : ℝ} (ha : 0≤a) :
    pathBudget (fun _=>a) l p≤10*a := by
  unfold pathBudget
  rw [walkSum_const_bound,walkSum_const_bound]
  have h : ((directions p).length:ℝ)≤4 := by
    exact_mod_cast SU2WilsonAveragedStability.directions_length p
  linarith only [mul_le_mul_of_nonneg_right h ha]

private lemma pathRow_jet (U : ℝ → Field n) (X : ℝ → Field (doubleIndex n)) (a : ℝ)
    (hU : ∀l,UnitCurveJet (fun t=>quaternion (U t l)) 0 a)
    (hX : ∀l,UnitCurveJet (fun t=>quaternion (X t l)) 0 a)
    (x : Site 4 n) (l : Link 4 n) (p : PathIndex) (g : ℝ → SU2) {b : ℝ}
    (hg : UnitCurveJet (fun t=>quaternion (g t)) 0 b) :
    UnitCurveJet (fun t=>quaternion (pathRow x l (U t) (X t) p (g t)))
      0 (pathBudget (fun _=>a) l p+b+a) := by
  have hp := unitCurveJet_path X (fun _=>a) 0 hX l p
  by_cases hl : l.1=x
  · simpa only [pathRow,hl,ite_true,quaternion_mul,quaternion_inv_star] using
      (hp.mul hg).mul (hU l).conjugate
  · simpa only [pathRow,hl,ite_false,quaternion_mul,quaternion_inv_star] using
      (hp.conjugate.mul hg).mul (hU l)

/-- A physical link curve pays the source slope using only the first two
field layers. The twenty-two factors are the two ten-link path words
and the two current link factors. -/
theorem neighborDeficit_deriv_sq_le_of_linkJets (x : Site 4 n)
    (U : ℝ → Field n) (X : ℝ → Field (doubleIndex n)) {a : ℝ} (ha : 0≤a)
    (hU : ∀l,UnitCurveJet (fun t=>quaternion (U t l)) 0 a)
    (hX : ∀l,UnitCurveJet (fun t=>quaternion (X t l)) 0 a) :
    (deriv (fun t=>neighborDeficit x (U t) (X t)) 0)^2≤
      7744*neighborDeficit x (U 0) (X 0)*a^2 := by
  have hp (p : TwoStepIndex n) :
      ‖deriv (fun t=>quaternion (twoStepWord x (U t) (X t) p)) 0‖≤22*a := by
    have h := pathRow_jet U X a hU hX x p.1 p.2.2.1 _
      (pathRow_jet U X a hU hX (oppositeEndpoint x p.1) p.2.1 p.2.2.2 _ (UnitCurveJet.const 1 0))
    have h₁ := pathBudget_const_le p.1 p.2.2.1 ha
    have h₂ := pathBudget_const_le p.2.1 p.2.2.2 ha
    exact h.speed.trans (by linarith only [h₁,h₂])
  have hs := sum_le_sum (s:=twoStepPaths x) (fun p _=>
    pow_le_pow_left₀ (norm_nonneg _) (hp p) 2)
  simp only [sum_const,card_twoStepPaths,nsmul_eq_mul] at hs
  have h := neighborDeficit_deriv_sq_le x U X (fun l=>(hU l).smooth) (fun l=>(hX l).smooth)
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0≤(1/1024:ℝ)*neighborDeficit x (U 0) (X 0) from
      mul_nonneg (by norm_num) (neighborDeficit_nonneg x _ _))
  nlinarith only [h,hm]

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingAlignmentTangent
