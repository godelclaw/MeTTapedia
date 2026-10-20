import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

/-!
# Finite-range inverse bounds from quadratic coercivity

A positive Hermitian matrix with lower quadratic rate gamma and upper
rate M has a contracting normalized remainder I-H/M. Every power has
finite propagation. The exact finite geometric identity therefore bounds
an inverse entry by (1-gamma/M)^N/gamma whenever N times the interaction
range is at most the distance between the coordinates. The exponential
version has rate -log(1-gamma/M)/R and prefactor 1/(gamma*(1-gamma/M)).

The matrix norm is the Euclidean operator norm. The estimate includes
coincident coordinates and the empty truncation N=0; no row-count or
volume factor is introduced. A separate application must establish the
actual matrix's coercivity, upper bound and geometric range.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
namespace Mettapedia.ProbabilityTheory.FiniteRangeResolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eigenvector_mass (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (i : ι) :
    (∑k,‖hH.eigenvectorBasis i k‖^2)=1 := by
  rw [←EuclideanSpace.norm_sq_eq]
  simp only [hH.eigenvectorBasis.orthonormal.norm_eq_one,one_pow]

lemma norm_le_of_quadratic (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {q : ℝ}
    (hq : 0≤q) (h : ∀v : ι → ℂ,|quadratic H v|≤q*(∑i,‖v i‖^2)) : ‖H‖≤q := by
  have he (i : ι) : |hH.eigenvalues i|≤q := by
    have hv:=h (hH.eigenvectorBasis i)
    rw [eigenvector_mass,mul_one] at hv
    rw [hH.eigenvalues_eq]
    change |quadratic H (hH.eigenvectorBasis i)|≤q
    exact hv
  conv_lhs=>rw [hH.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply,←Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hq).mpr
  intro i
  simpa only [Function.comp_apply,RCLike.norm_ofReal] using he i

lemma entry_norm_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖≤‖A‖ := by
  let e : EuclideanSpace ℂ ι:=PiLp.single 2 j 1
  have h:=(A.l2_opNorm_mulVec e)
  have he : ‖e‖=1:=by simp only [e,PiLp.norm_single,norm_one]
  rw [he,mul_one] at h
  have hi:=PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)) i
  have hh:=hi.trans h
  change ‖(A *ᵥ Pi.single j (1:ℂ)) i‖≤‖A‖ at hh
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hh

lemma quadratic_step (H : Matrix ι ι ℂ) (M : ℝ) (v : ι → ℂ) :
    quadratic (1-((M⁻¹:ℝ):ℂ) • H) v=(∑i,‖v i‖^2)-quadratic H v/M := by
  simp only [quadratic,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←normSum_eq_dot,Complex.ofReal_re]
  ring

lemma step_norm_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {γ M : ℝ}
    (hγ : 0<γ) (hM : γ<M)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2)) :
    ‖1-((M⁻¹:ℝ):ℂ) • H‖≤1-γ/M := by
  have hm : 0<M:=hγ.trans hM
  have hq : 0≤1-γ/M:=by rw [sub_nonneg,div_le_one₀ hm];exact hM.le
  apply norm_le_of_quadratic _ (Matrix.isHermitian_one.sub (hH.smul (by simp only [isSelfAdjoint_iff,Complex.star_def,Complex.conj_ofReal]))) hq
  intro v
  rw [quadratic_step,abs_of_nonneg (by
    have h:=div_le_div_of_nonneg_right (hhi v) hm.le
    rw [mul_div_cancel_left₀ _ hm.ne'] at h
    linarith only [h])]
  have hl:=div_le_div_of_nonneg_right (hlo v) hm.le
  have hl' : (γ/M)*(∑i,‖v i‖^2)≤quadratic H v/M:=by simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hl
  nlinarith only [hl']

lemma inverse_norm_le (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ : ℝ}
    (hγ : 0<γ) (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v) :
    ‖H⁻¹‖≤γ⁻¹ := by
  apply norm_le_of_quadratic _ hH.inv.isHermitian (inv_nonneg.mpr hγ.le)
  intro v
  rw [abs_of_nonneg (show 0≤quadratic H⁻¹ v from (Complex.nonneg_iff.mp (hH.inv.posSemidef.dotProduct_mulVec_nonneg v)).1)]
  simpa only [div_eq_mul_inv,mul_comm] using inverse_quadratic_le H hH hγ hlo v

lemma inverse_entry_tail (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M q : ℝ}
    (hγ : 0<γ) (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hq : 0≤q) (hstep : ‖1-((M⁻¹:ℝ):ℂ) • H‖≤q) (N : ℕ) (i j : ι)
    (hz : ∀k<N,((1-((M⁻¹:ℝ):ℂ) • H)^k) i j=0) :
    ‖H⁻¹ i j‖≤q^N/γ := by
  have : Nonempty ι:=⟨i⟩
  let P : Matrix ι ι ℂ:=1-((M⁻¹:ℝ):ℂ) • H
  have hm : H*H⁻¹=1:=Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hg : ((M⁻¹:ℝ):ℂ) • (∑k∈range N,P^k)=H⁻¹-P^N*H⁻¹ := by
    calc
      _=(∑k∈range N,P^k)*(1-P)*H⁻¹ := by
        simp only [P,sub_sub_cancel,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hm,Matrix.mul_one]
      _=_:=by rw [geom_sum_mul_neg,sub_mul,one_mul]
  have hs : (∑k∈range N,(P^k) i j)=0 := by
    apply sum_eq_zero
    intro k hk
    exact hz k (mem_range.mp hk)
  have he:=congrArg (fun A : Matrix ι ι ℂ=>A i j) hg
  simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.sub_apply] at he
  rw [hs,smul_zero] at he
  have heq : H⁻¹ i j=(P^N*H⁻¹) i j:=(sub_eq_zero.mp he.symm)
  rw [heq]
  calc
    _≤‖P^N*H⁻¹‖:=entry_norm_le _ i j
    _≤‖P^N‖*‖H⁻¹‖:=norm_mul_le _ _
    _≤q^N*γ⁻¹:=mul_le_mul ((norm_pow_le P N).trans (pow_le_pow_left₀ (norm_nonneg P) hstep N))
      (inverse_norm_le H hH hγ hlo) (norm_nonneg _) (pow_nonneg hq N)
    _=_:=by rw [div_eq_mul_inv]

section Geometry
variable [PseudoMetricSpace ι]

def FiniteRange (A : Matrix ι ι ℂ) (R : ℝ) : Prop:=∀i j,R<dist i j → A i j=0

lemma finiteRange_pow {A : Matrix ι ι ℂ} {R : ℝ} (hA : FiniteRange A R) :
    ∀n : ℕ,FiniteRange (A^n) ((n:ℝ)*R) := by
  intro n
  induction n with
  | zero=>
    intro i j h
    have hij : i≠j:=by intro he;subst j;simp only [dist_self,Nat.cast_zero,zero_mul,lt_self_iff_false] at h
    simp only [pow_zero,Matrix.one_apply_ne hij]
  | succ n ih=>
    intro i j h
    rw [pow_succ,Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases hik : (n:ℝ)*R<dist i k
    · rw [ih i k hik,zero_mul]
    · have hkj : R<dist k j := by
        have ht:=dist_triangle i k j
        have hi:=le_of_not_gt hik
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
        linarith
      rw [hA k j hkj,mul_zero]

lemma inverse_entry_geometric (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M R : ℝ}
    (hγ : 0<γ) (hM : γ<M) (hR : 0<R)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hrange : FiniteRange H R) (N : ℕ) (i j : ι) (hd : (N:ℝ)*R≤dist i j) :
    ‖H⁻¹ i j‖≤(1-γ/M)^N/γ := by
  have hm : 0<M:=hγ.trans hM
  have hq : 0≤1-γ/M:=by rw [sub_nonneg,div_le_one₀ hm];exact hM.le
  have hp : FiniteRange (1-((M⁻¹:ℝ):ℂ) • H) R := by
    intro i j hij
    have hn : i≠j:=by intro he;subst j;rw [dist_self] at hij;linarith
    simp only [Matrix.sub_apply,Matrix.one_apply_ne hn,Matrix.smul_apply,hrange i j hij,smul_zero,sub_zero]
  apply inverse_entry_tail H hH hγ hlo hq (step_norm_le H hH.isHermitian hγ hM hlo hhi) N i j
  intro k hk
  apply finiteRange_pow hp k i j
  have hkn : (k:ℝ)<N:=by exact_mod_cast hk
  exact (mul_lt_mul_of_pos_right hkn hR).trans_le hd

end Geometry
lemma geometric_floor_bound {q R d : ℝ} (hq : 0<q) (hq1 : q<1) :
    q^⌊d/R⌋₊≤q⁻¹*Real.exp ((Real.log q/R)*d) := by
  have hl : Real.log q<0:=Real.log_neg hq hq1
  have hf : d/R-1≤(⌊d/R⌋₊:ℝ):=(Nat.sub_one_lt_floor (d/R)).le
  have hm:=mul_le_mul_of_nonpos_right hf hl.le
  calc
    _=Real.exp ((⌊d/R⌋₊:ℝ)*Real.log q):=by rw [Real.exp_nat_mul,Real.exp_log hq]
    _≤Real.exp ((d/R-1)*Real.log q):=Real.exp_le_exp.mpr hm
    _=q⁻¹*Real.exp ((Real.log q/R)*d):=by
      rw [show (d/R-1)*Real.log q=-Real.log q+(Real.log q/R)*d by ring,
        Real.exp_add,Real.exp_neg,Real.exp_log hq]

lemma inverse_entry_exponential [PseudoMetricSpace ι]
    (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M R : ℝ}
    (hγ : 0<γ) (hM : γ<M) (hR : 0<R)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hrange : FiniteRange H R) (i j : ι) :
    ‖H⁻¹ i j‖≤(γ*(1-γ/M))⁻¹*Real.exp ((Real.log (1-γ/M)/R)*dist i j) := by
  have hm : 0<M:=hγ.trans hM
  have hq : 0<1-γ/M:=by rw [sub_pos,div_lt_one₀ hm];exact hM
  have hq1 : 1-γ/M<1:=by have h:=div_pos hγ hm;linarith
  have hf : (⌊dist i j/R⌋₊:ℝ)*R≤dist i j:=
    (le_div_iff₀ hR).mp (Nat.floor_le (div_nonneg dist_nonneg hR.le))
  have h:=inverse_entry_geometric H hH hγ hM hR hlo hhi hrange ⌊dist i j/R⌋₊ i j hf
  have hp:=div_le_div_of_nonneg_right (geometric_floor_bound (R:=R) (d:=dist i j) hq hq1) hγ.le
  apply h.trans (hp.trans_eq ?_)
  field_simp

end Mettapedia.ProbabilityTheory.FiniteRangeResolvent
