import Mettapedia.ProbabilityTheory.FiniteRangeResolvent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
/-!
# Local polynomial approximations to positive matrix logarithms

For a positive Hermitian matrix with quadratic rates 0 < gamma < M,
put q = 1-gamma/M and P = I-H/M. The degree-N approximation
log(M) I - sum_{k=1}^N P^k/k has operator-norm error at most
q^(N+1)/(1-q). Its trace gives a log-determinant approximation with
an additional dimension factor. Ratios have twice that error.

Finite propagation makes the polynomial local. The actual matrix
logarithm, defined by continuous functional calculus, has exponential
entry decay with rate -log(q)/R and explicit prefactor
q^(-1) (abs(log M) + (1-q)^(-1)). Near and coincident entries are included.
Local diagonal unitary equivalence of rows also preserves finite trace
powers. An application must construct its actual local phase maps;
this general lemma supplies no sign for a determinant ratio.

All matrix norms are Euclidean operator norms. No matrix-size factor
enters the operator-norm or individual-entry errors.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent
namespace Mettapedia.ProbabilityTheory.FiniteRangeLogDet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def step (H : Matrix ι ι ℂ) (M : ℝ) : Matrix ι ι ℂ:=1-((M⁻¹:ℝ):ℂ) • H

def truncation (H : Matrix ι ι ℂ) (M : ℝ) (N : ℕ) : ℝ:=
  (Fintype.card ι:ℝ)*Real.log M-
    ∑k∈range N,((step H M)^(k+1)).trace.re/(k+1)

lemma trace_conj_unitary (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace=A.trace := by
  simp only [Unitary.conjStarAlgAut_apply,←Unitary.coe_star]
  rw [Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star,Unitary.coe_star_mul_self,Matrix.one_mul]

lemma trace_step_pow (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (M : ℝ) (k : ℕ) :
    ((step H M)^k).trace.re=∑i,(1-hH.eigenvalues i/M)^k := by
  let f:=Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary)
  have hf : f (step H M)=Matrix.diagonal (fun i=>((1-hH.eigenvalues i/M:ℝ):ℂ)) := by
    change (Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary))
      (1-((M⁻¹:ℝ):ℂ) • H)=_
    rw [map_sub,map_one,map_smul,hH.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,Matrix.diagonal_apply,
        Function.comp_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
      rw [div_eq_mul_inv]
      push_cast
      rw [mul_comm]
      rfl
    · simp [Matrix.sub_apply,Matrix.one_apply_ne hij,Matrix.smul_apply,hij]
  rw [←trace_conj_unitary (star hH.eigenvectorUnitary) ((step H M)^k)]
  change (f ((step H M)^k)).trace.re=_
  rw [map_pow,hf,Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp only [Pi.pow_apply,←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.ofReal_re]

lemma logdet_eq (H : Matrix ι ι ℂ) (hH : H.PosDef) :
    Real.log H.det.re=∑i,Real.log (hH.isHermitian.eigenvalues i) := by
  have he : H.det.re=∏i,hH.isHermitian.eigenvalues i := by
    rw [hH.isHermitian.det_eq_prod_eigenvalues]
    norm_cast
  rw [he,Real.log_prod (fun i _=>(hH.eigenvalues_pos i).ne')]

lemma scalar_tail {ell γ M : ℝ} (hγ : 0<γ) (hM : γ<M)
    (hlo : γ≤ell) (hhi : ell≤M) (N : ℕ) :
    |Real.log ell-Real.log M+∑k∈range N,(1-ell/M)^(k+1)/(k+1)|≤
      (1-γ/M)^(N+1)/(1-(1-γ/M)) := by
  have hm : 0<M:=hγ.trans hM
  have hl : 0<ell:=hγ.trans_le hlo
  have hx0 : 0≤1-ell/M:=sub_nonneg.mpr ((div_le_one₀ hm).mpr hhi)
  have hq0 : 0≤1-γ/M:=sub_nonneg.mpr ((div_le_one₀ hm).mpr hM.le)
  have hq1 : 1-γ/M<1:=by have h:=div_pos hγ hm;linarith
  have hxq : 1-ell/M≤1-γ/M:=by
    have h:=div_le_div_of_nonneg_right hlo hm.le
    linarith
  have hx1 : |1-ell/M|<1:=by rw [abs_of_nonneg hx0];exact hxq.trans_lt hq1
  have h:=Real.abs_log_sub_add_sum_range_le hx1 N
  rw [show 1-(1-ell/M)=ell/M by ring,Real.log_div hl.ne' hm.ne',abs_of_nonneg hx0] at h
  have hb : (1-ell/M)^(N+1)/(1-(1-ell/M))≤(1-γ/M)^(N+1)/(1-(1-γ/M)) := by
    gcongr
  simpa only [add_comm] using h.trans hb

lemma eigenvalues_bounds (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {γ M : ℝ}
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2)) (i : ι) :
    γ≤hH.eigenvalues i ∧ hH.eigenvalues i≤M := by
  have hl:=hlo (hH.eigenvectorBasis i)
  have hh:=hhi (hH.eigenvectorBasis i)
  rw [eigenvector_mass,mul_one] at hl hh
  rw [hH.eigenvalues_eq]
  exact ⟨hl,hh⟩

lemma logdet_truncation_error (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M : ℝ}
    (hγ : 0<γ) (hM : γ<M)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2)) (N : ℕ) :
    |Real.log H.det.re-truncation H M N|≤
      (Fintype.card ι:ℝ)*(1-γ/M)^(N+1)/(1-(1-γ/M)) := by
  have hs (i : ι):=scalar_tail hγ hM
    (eigenvalues_bounds H hH.isHermitian hlo hhi i).1
    (eigenvalues_bounds H hH.isHermitian hlo hhi i).2 N
  have he : Real.log H.det.re-truncation H M N=
      ∑i,(Real.log (hH.isHermitian.eigenvalues i)-Real.log M+
        ∑k∈range N,(1-hH.isHermitian.eigenvalues i/M)^(k+1)/(k+1)) := by
    rw [logdet_eq H hH]
    simp only [truncation,trace_step_pow H hH.isHermitian,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_div]
    ring
  rw [he]
  calc
    _≤∑i,|Real.log (hH.isHermitian.eigenvalues i)-Real.log M+
      ∑k∈range N,(1-hH.isHermitian.eigenvalues i/M)^(k+1)/(k+1)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,(1-γ/M)^(N+1)/(1-(1-γ/M)):=Finset.sum_le_sum (fun i _=>hs i)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

lemma logdet_ratio_truncation_error (H K : Matrix ι ι ℂ) (hH : H.PosDef) (hK : K.PosDef)
    {γ M : ℝ} (hγ : 0<γ) (hM : γ<M)
    (hHlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hHhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hKlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic K v)
    (hKhi : ∀v : ι → ℂ,quadratic K v≤M*(∑i,‖v i‖^2)) (N : ℕ) :
    |(Real.log H.det.re-Real.log K.det.re)-(truncation H M N-truncation K M N)|≤
      2*(Fintype.card ι:ℝ)*(1-γ/M)^(N+1)/(1-(1-γ/M)) := by
  have hh:=logdet_truncation_error H hH hγ hM hHlo hHhi N
  have hk:=logdet_truncation_error K hK hγ hM hKlo hKhi N
  have ht:=abs_sub (Real.log H.det.re-truncation H M N)
    (Real.log K.det.re-truncation K M N)
  have he : (Real.log H.det.re-Real.log K.det.re)-(truncation H M N-truncation K M N)=
      (Real.log H.det.re-truncation H M N)-(Real.log K.det.re-truncation K M N):=by ring
  rw [he]
  calc
    _≤|Real.log H.det.re-truncation H M N|+|Real.log K.det.re-truncation K M N|:=ht
    _≤(Fintype.card ι:ℝ)*(1-γ/M)^(N+1)/(1-(1-γ/M))+
      (Fintype.card ι:ℝ)*(1-γ/M)^(N+1)/(1-(1-γ/M)):=add_le_add hh hk
    _=_:=by ring

def logPolynomial (H : Matrix ι ι ℂ) (M : ℝ) (N : ℕ) : Matrix ι ι ℂ:=
  Real.log M • (1 : Matrix ι ι ℂ)-∑k∈range N,((k+1:ℕ):ℝ)⁻¹ • (step H M)^(k+1)

lemma cfc_step (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (M : ℝ) :
    cfc (fun x : ℝ=>1-x/M) H=step H M := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H):=(Matrix.finite_real_spectrum (A:=H)).continuousOn f
  have he : (fun x : ℝ=>x/M)=(fun x=>M⁻¹*x):=by funext x;ring
  rw [cfc_sub (fun _ : ℝ=>1) (fun x=>x/M) H (hc _) (hc _),cfc_const 1 H hH.isSelfAdjoint,he,
    cfc_const_mul_id M⁻¹ H hH.isSelfAdjoint]
  simp only [step,map_one,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rfl

lemma log_remainder_cfc (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (M : ℝ) (N : ℕ) :
    cfc (fun x : ℝ=>Real.log x-Real.log M+∑k∈range N,(1-x/M)^(k+1)/(k+1)) H=
      cfc Real.log H-logPolynomial H M N := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H):=(Matrix.finite_real_spectrum (A:=H)).continuousOn f
  have hs : cfc (fun x : ℝ=>∑k∈range N,(1-x/M)^(k+1)/(k+1)) H=
      ∑k∈range N,((k+1:ℕ):ℝ)⁻¹ • (step H M)^(k+1) := by
    have he : (fun x : ℝ=>∑k∈range N,(1-x/M)^(k+1)/(k+1))=
        ∑k∈range N,fun x : ℝ=>((k+1:ℕ):ℝ)⁻¹*(1-x/M)^(k+1) := by
      funext x
      simp only [Finset.sum_apply]
      apply sum_congr rfl
      intro k _
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    rw [he,cfc_sum _ H (range N) (fun _ _=>hc _)]
    apply sum_congr rfl
    intro k _
    rw [cfc_const_mul _ _ H (hc _),cfc_pow _ _ H (hc _) hH.isSelfAdjoint,cfc_step H hH M]
  rw [cfc_add H _ _ (hc _) (hc _),hs,
    cfc_sub Real.log (fun _=>Real.log M) H (hc _) (hc _),cfc_const _ H hH.isSelfAdjoint]
  simp only [logPolynomial,Algebra.algebraMap_eq_smul_one]
  abel

lemma log_remainder_norm (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M : ℝ}
    (hγ : 0<γ) (hM : γ<M)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2)) (N : ℕ) :
    ‖cfc Real.log H-logPolynomial H M N‖≤(1-γ/M)^(N+1)/(1-(1-γ/M)) := by
  rw [←log_remainder_cfc H hH.isHermitian M N,hH.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,←Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  have hm : 0<M:=hγ.trans hM
  have hq0 : 0≤1-γ/M:=sub_nonneg.mpr ((div_le_one₀ hm).mpr hM.le)
  have hq1 : 1-γ/M<1:=by have h:=div_pos hγ hm;linarith
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (pow_nonneg hq0 _) (sub_pos.mpr hq1).le)).mpr
  intro i
  simpa only [Function.comp_apply,RCLike.norm_ofReal] using scalar_tail hγ hM
    (eigenvalues_bounds H hH.isHermitian hlo hhi i).1
    (eigenvalues_bounds H hH.isHermitian hlo hhi i).2 N

lemma trace_log_eq_logdet (H : Matrix ι ι ℂ) (hH : H.PosDef) :
    (cfc Real.log H).trace.re=Real.log H.det.re := by
  rw [hH.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,trace_conj_unitary,Matrix.trace_diagonal,logdet_eq H hH]
  simp only [Function.comp_apply]
  norm_cast

section Geometry
variable [PseudoMetricSpace ι]

omit [Fintype ι] in
lemma step_range (H : Matrix ι ι ℂ) (M : ℝ) {R : ℝ} (hR : 0≤R)
    (hH : FiniteRange H R) : FiniteRange (step H M) R := by
  intro i j hij
  have hn : i≠j:=by intro he;subst j;rw [dist_self] at hij;linarith
  simp only [step,Matrix.sub_apply,Matrix.one_apply_ne hn,Matrix.smul_apply,hH i j hij,smul_zero,sub_zero]

lemma logPolynomial_range (H : Matrix ι ι ℂ) (M : ℝ) {R : ℝ} (hR : 0≤R)
    (hH : FiniteRange H R) (N : ℕ) : FiniteRange (logPolynomial H M N) ((N:ℝ)*R) := by
  intro i j hd
  have hn : i≠j:=by
    intro he;subst j;rw [dist_self] at hd
    exact (mul_nonneg (Nat.cast_nonneg N) hR).not_gt hd
  simp only [logPolynomial,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hn,smul_zero,
    Matrix.sum_apply,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro k hk
  have hkN : k+1≤N:=by exact Nat.succ_le_of_lt (mem_range.mp hk)
  have hkn : ((k+1:ℕ):ℝ)*R≤(N:ℝ)*R:=mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hR
  rw [finiteRange_pow (step_range H M hR hH) (k+1) i j (hkn.trans_lt hd),smul_zero]

lemma log_entry_tail (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M R : ℝ}
    (hγ : 0<γ) (hM : γ<M) (hR : 0≤R)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hrange : FiniteRange H R) (N : ℕ) (i j : ι) (hd : (N:ℝ)*R<dist i j) :
    ‖cfc Real.log H i j‖≤(1-γ/M)^(N+1)/(1-(1-γ/M)) := by
  have he:=entry_norm_le (cfc Real.log H-logPolynomial H M N) i j
  rw [Matrix.sub_apply,logPolynomial_range H M hR hrange N i j hd,sub_zero] at he
  exact he.trans (log_remainder_norm H hH hγ hM hlo hhi N)

omit [PseudoMetricSpace ι] in
lemma log_norm_le [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M : ℝ}
    (hγ : 0<γ) (hM : γ<M)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2)) :
    ‖cfc Real.log H‖≤|Real.log M|+(1-γ/M)/(1-(1-γ/M)) := by
  have he:=log_remainder_norm H hH hγ hM hlo hhi 0
  simp only [logPolynomial,Finset.range_zero,Finset.sum_empty,sub_zero,zero_add,pow_one] at he
  have hn:=norm_add_le (cfc Real.log H-Real.log M • (1:Matrix ι ι ℂ))
    (Real.log M • (1:Matrix ι ι ℂ))
  rw [sub_add_cancel,norm_smul,norm_one,Real.norm_eq_abs,mul_one] at hn
  linarith only [hn,he]

lemma log_entry_exponential (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M R : ℝ}
    (hγ : 0<γ) (hM : γ<M) (hR : 0<R)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hrange : FiniteRange H R) (i j : ι) :
    ‖cfc Real.log H i j‖≤
      (1-γ/M)⁻¹*(|Real.log M|+(1-(1-γ/M))⁻¹)*
        Real.exp ((Real.log (1-γ/M)/R)*dist i j) := by
  have : Nonempty ι:=⟨i⟩
  let q:=1-γ/M
  have hm : 0<M:=hγ.trans hM
  have hq0 : 0<q:=by dsimp only [q];rw [sub_pos,div_lt_one₀ hm];exact hM
  have hq1 : q<1:=by dsimp only [q];have h:=div_pos hγ hm;linarith
  have hden : 0<1-q:=sub_pos.mpr hq1
  let d:=dist i j
  change ‖cfc Real.log H i j‖≤q⁻¹*(|Real.log M|+(1-q)⁻¹)*Real.exp ((Real.log q/R)*d)
  by_cases hd : d<R
  · have harg : Real.log q≤(Real.log q/R)*d := by
      have h:=mul_le_mul_of_nonpos_left hd.le (Real.log_neg hq0 hq1).le
      calc
        _≤Real.log q*d/R:=(le_div_iff₀ hR).mpr h
        _=_:=by ring
    have hexp : q≤Real.exp ((Real.log q/R)*d):=by
      simpa only [Real.exp_log hq0] using Real.exp_le_exp.mpr harg
    have hbase : ‖cfc Real.log H i j‖≤|Real.log M|+(1-q)⁻¹ := by
      apply (entry_norm_le (cfc Real.log H) i j).trans
      apply (log_norm_le H hH hγ hM hlo hhi).trans
      change |Real.log M|+q/(1-q)≤_
      have h:=div_le_div_of_nonneg_right hq1.le hden.le
      simpa only [one_div,add_comm] using add_le_add_left h |Real.log M|
    have hfac : 1≤q⁻¹*Real.exp ((Real.log q/R)*d):=by
      have h:=mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hq0.le)
      rwa [inv_mul_cancel₀ hq0.ne'] at h
    have hn : 0≤|Real.log M|+(1-q)⁻¹:=add_nonneg (abs_nonneg _) (inv_nonneg.mpr hden.le)
    have he:=mul_le_mul_of_nonneg_left hfac hn
    apply hbase.trans
    convert he using 1 <;> ring
  · have hdR : R≤d:=le_of_not_gt hd
    have hfloor : 1≤⌊d/R⌋₊:=by
      apply (Nat.le_floor_iff (div_nonneg (show 0≤d from dist_nonneg) hR.le)).mpr
      simp only [Nat.cast_one]
      exact (le_div_iff₀ hR).mpr (by simpa using hdR)
    have hf : (⌊d/R⌋₊:ℝ)*R≤d:=
      (le_div_iff₀ hR).mp (Nat.floor_le (div_nonneg (show 0≤d from dist_nonneg) hR.le))
    have hn : ((⌊d/R⌋₊-1:ℕ):ℝ)*R<d:=by
      rw [Nat.cast_sub hfloor,Nat.cast_one]
      nlinarith only [hf,hR]
    have he:=log_entry_tail H hH hγ hM hR.le hlo hhi hrange (⌊d/R⌋₊-1) i j hn
    rw [Nat.sub_add_cancel hfloor] at he
    change ‖cfc Real.log H i j‖≤q^⌊d/R⌋₊/(1-q) at he
    have hg:=div_le_div_of_nonneg_right (geometric_floor_bound (R:=R) (d:=d) hq0 hq1) hden.le
    apply he.trans (hg.trans ?_)
    have hnn : 0≤q⁻¹*Real.exp ((Real.log q/R)*d):=mul_nonneg (inv_nonneg.mpr hq0.le) (Real.exp_pos _).le
    have ha : (1-q)⁻¹≤|Real.log M|+(1-q)⁻¹:=le_add_of_nonneg_left (abs_nonneg _)
    have he:=mul_le_mul_of_nonneg_left ha hnn
    convert he using 1 <;> ring

lemma pow_row_eq_of_local_rows (A B : Matrix ι ι ℂ) {R : ℝ} (hR : 0≤R)
    (hA : FiniteRange A R) (i : ι) (N : ℕ)
    (he : ∀x,dist i x≤(N:ℝ)*R → ∀y,A x y=B x y) :
    ∀k≤N,∀j,(A^k) i j=(B^k) i j := by
  intro k
  induction k with
  | zero=>intro _ j;simp only [pow_zero]
  | succ k ih=>
    intro hk j
    have hkn : k≤N:=by omega
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro x _
    rw [←ih hkn x]
    by_cases hx : (k:ℝ)*R<dist i x
    · rw [finiteRange_pow hA k i x hx,zero_mul,zero_mul]
    · rw [he x ((le_of_not_gt hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hR)) j]

omit [PseudoMetricSpace ι] in
lemma diagonal_conj_pow (d : ι → ℂ) (hd : ∀i,‖d i‖=1) (B : Matrix ι ι ℂ) (k : ℕ) :
    (Matrix.diagonal d*B*Matrix.diagonal (star d))^k=
      Matrix.diagonal d*(B^k)*Matrix.diagonal (star d) := by
  have hdd : Matrix.diagonal (star d)*Matrix.diagonal d=(1 : Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Pi.star_apply,Matrix.one_apply_eq]
      rw [Complex.star_def,Complex.conj_mul',hd i];norm_num
    · simp [Matrix.one_apply_ne hij,hij]
  have hdd' : Matrix.diagonal d*Matrix.diagonal (star d)=(1 : Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_mul_diagonal] at hdd ⊢
    simpa only [mul_comm] using hdd
  induction k with
  | zero=>simpa only [pow_zero,Matrix.mul_one] using hdd'.symm
  | succ k ih=>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (Matrix.diagonal (star d)) (Matrix.diagonal d) (B*Matrix.diagonal (star d)),hdd,Matrix.one_mul]

lemma local_diagonal_conj_trace_pow (A B : Matrix ι ι ℂ) {R : ℝ} (hR : 0≤R)
    (hA : FiniteRange A R) (N : ℕ)
    (d : ι → ι → ℂ) (hd : ∀i x,‖d i x‖=1)
    (he : ∀i x,dist i x≤(N:ℝ)*R → ∀y,A x y=d i x*B x y*star (d i y))
    (k : ℕ) (hk : k≤N) : (A^k).trace=(B^k).trace := by
  apply sum_congr rfl
  intro i _
  let C : Matrix ι ι ℂ:=Matrix.diagonal (d i)*B*Matrix.diagonal (star (d i))
  have hc : ∀x,dist i x≤(N:ℝ)*R → ∀y,A x y=C x y := by
    intro x hx y
    rw [he i x hx y]
    simp only [C,Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.star_apply]
  have hp:=pow_row_eq_of_local_rows A C hR hA i N hc k hk i
  change (A^k) i i=(B^k) i i
  rw [hp,diagonal_conj_pow (d i) (hd i) B k]
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.star_apply]
  have hunit : d i i*star (d i i)=1 := by
    rw [Complex.star_def,mul_comm,Complex.conj_mul',hd i i];norm_num
  calc
    _=(d i i*star (d i i))*(B^k) i i:=by ring
    _=_:=by rw [hunit,one_mul]

end Geometry

end Mettapedia.ProbabilityTheory.FiniteRangeLogDet
