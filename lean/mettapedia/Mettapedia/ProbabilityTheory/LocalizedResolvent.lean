import Mettapedia.ProbabilityTheory.FiniteRangeResolvent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Inverse bounds for exponentially localized positive matrices

Let a positive Hermitian matrix have quadratic rates `0 < gamma < M` and
an eta-weighted row bound C. The normalized remainder `P = I-H/M` has
operator norm at most q = 1-gamma/M and weighted row bound A = 1+C/M.
Its powers have both bounds q^k and A^k exp(-eta*d). Interpolating gives
spatial rate

`eta * (-log q) / (2 * (log A - log q))`.

The exact finite geometric identity then bounds every inverse entry by
`(2/gamma) * exp(-rate*d)`. A separate counting estimate gives weighted
inverse rows. No finite interaction range, number of coordinates or
infinite-volume limit enters these constants. Pseudometrics and coincident
coordinates are allowed. Applications must prove the actual matrix's gap,
upper rate and weighted row bound.

This is a finite quantitative power-interpolation argument of the type used
for localized inverses by Jaffard, Ann. Inst. H. Poincare C 7 (1990),
461--476, Proposition 2. No infinite-matrix theorem is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Matrix Filter
open scoped Classical Topology ComplexOrder Matrix Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent
namespace Mettapedia.ProbabilityTheory.LocalizedResolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]

def WeightedRows (A : Matrix ι ι ℂ) (η C : ℝ) : Prop :=
  ∀i, (∑j, Real.exp (η*dist i j)*‖A i j‖) ≤ C

lemma weightedRows_one (η : ℝ) : WeightedRows (1 : Matrix ι ι ℂ) η 1 := by
  intro i
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp


omit [DecidableEq ι] in
lemma weightedRows_mul {A B : Matrix ι ι ℂ} {η C D : ℝ}
    (hη : 0≤η) (hA : WeightedRows A η C) (hB : WeightedRows B η D) (hD : 0≤D) :
    WeightedRows (A*B) η (C*D) := by
  intro i
  have he (j k : ι) :
      Real.exp (η*dist i j)*‖A i k*B k j‖≤
      (Real.exp (η*dist i k)*‖A i k‖)*(Real.exp (η*dist k j)*‖B k j‖) := by
    have hd:=mul_le_mul_of_nonneg_left (dist_triangle i k j) hη
    have hx:=Real.exp_le_exp.mpr hd
    rw [mul_add,Real.exp_add] at hx
    rw [norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg (A i k)) (norm_nonneg (B k j)))]
  calc
    _≤∑j,∑k,(Real.exp (η*dist i k)*‖A i k‖)*(Real.exp (η*dist k j)*‖B k j‖) := by
      apply sum_le_sum
      intro j _
      calc
        _≤Real.exp (η*dist i j)*(∑k,‖A i k*B k j‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
        _=∑k,Real.exp (η*dist i j)*‖A i k*B k j‖ := by rw [mul_sum]
        _≤_:=sum_le_sum (fun k _=>he j k)
    _=∑k,(Real.exp (η*dist i k)*‖A i k‖)*(∑j,Real.exp (η*dist k j)*‖B k j‖) := by
      rw [sum_comm]
      simp only [mul_sum]
    _≤∑k,(Real.exp (η*dist i k)*‖A i k‖)*D :=
      sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hB k) (by positivity))
    _=(∑k,Real.exp (η*dist i k)*‖A i k‖)*D := by rw [sum_mul]
    _≤C*D:=mul_le_mul_of_nonneg_right (hA i) hD

omit [DecidableEq ι] in
lemma weightedRows_add {A B : Matrix ι ι ℂ} {η C D : ℝ}
    (hA : WeightedRows A η C) (hB : WeightedRows B η D) :
    WeightedRows (A+B) η (C+D) := by
  intro i
  calc
    _≤∑j,Real.exp (η*dist i j)*(‖A i j‖+‖B i j‖) :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _))
    _=(∑j,Real.exp (η*dist i j)*‖A i j‖)+(∑j,Real.exp (η*dist i j)*‖B i j‖) := by
      simp only [mul_add,sum_add_distrib]
    _≤C+D:=add_le_add (hA i) (hB i)

omit [DecidableEq ι] in
lemma weightedRows_restrict {κ : Type*} [Fintype κ] [PseudoMetricSpace κ]
    (f : κ → ι) (hfi : Function.Injective f)
    (hf : ∀i j,dist i j≤dist (f i) (f j))
    {A : Matrix ι ι ℂ} {η C : ℝ} (hη : 0≤η) (hA : WeightedRows A η C) :
    WeightedRows (A.submatrix f f) η C := by
  intro i
  calc
    _≤∑j : κ,Real.exp (η*dist (f i) (f j))*‖A (f i) (f j)‖ :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf i j) hη)) (norm_nonneg _))
    _=∑j∈univ.image f,Real.exp (η*dist (f i) j)*‖A (f i) j‖ := by rw [sum_image hfi.injOn]
    _≤∑j : ι,Real.exp (η*dist (f i) j)*‖A (f i) j‖ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)
    _≤C:=hA (f i)

lemma weightedRows_pow {A : Matrix ι ι ℂ} {η C : ℝ}
    (hη : 0≤η) (hC : 0≤C) (hA : WeightedRows A η C) (k : ℕ) :
    WeightedRows (A^k) η (C^k) := by
  induction k with
  | zero=>simpa only [pow_zero] using weightedRows_one (ι:=ι) η
  | succ k ih=>simpa only [pow_succ] using weightedRows_mul hη ih hA hC

omit [DecidableEq ι] in
lemma weightedRows_entry {A : Matrix ι ι ℂ} {η C : ℝ}
    (hA : WeightedRows A η C) (i j : ι) :
    ‖A i j‖≤C*Real.exp (-η*dist i j) := by
  have hs : Real.exp (η*dist i j)*‖A i j‖≤C :=
    (single_le_sum (fun k (_ : k∈(univ : Finset ι))=>by positivity) (mem_univ j)).trans (hA i)
  calc
    _=(Real.exp (η*dist i j)*‖A i j‖)*Real.exp (-η*dist i j) := by
      rw [mul_right_comm,←Real.exp_add]
      ring_nf
      simp
    _≤C*Real.exp (-η*dist i j):=mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)

lemma weightedRows_step {H : Matrix ι ι ℂ} {η C M : ℝ}
    (hM : 0<M) (hH : WeightedRows H η C) :
    WeightedRows (1-((M⁻¹:ℝ):ℂ) • H) η (1+C/M) := by
  intro i
  calc
    _≤∑j,Real.exp (η*dist i j)*(‖(1 : Matrix ι ι ℂ) i j‖+M⁻¹*‖H i j‖) := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hs:=norm_sub_le ((1 : Matrix ι ι ℂ) i j) ((((M⁻¹:ℝ):ℂ) • H) i j)
      simpa only [Matrix.smul_apply,Matrix.sub_apply,norm_smul,smul_eq_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hM.le)] using hs
    _=(∑j,Real.exp (η*dist i j)*‖(1 : Matrix ι ι ℂ) i j‖)+
        M⁻¹*(∑j,Real.exp (η*dist i j)*‖H i j‖) := by
      simp only [mul_add,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    _≤1+M⁻¹*C:=add_le_add (weightedRows_one (ι:=ι) η i)
      (mul_le_mul_of_nonneg_left (hH i) (inv_nonneg.mpr hM.le))
    _=1+C/M:=by ring

def decayFraction (q A : ℝ) : ℝ := -Real.log q/(2*(Real.log A-Real.log q))

lemma decayFraction_pos {q A : ℝ} (hq : 0<q) (hq1 : q<1) (hA : 1≤A) :
    0<decayFraction q A := by
  have hl:=Real.log_neg hq hq1
  have hla:=Real.log_nonneg hA
  unfold decayFraction
  apply div_pos (by linarith) (by linarith)

lemma decayFraction_le_half {q A : ℝ} (hq : 0<q) (hq1 : q<1) (hA : 1≤A) :
    decayFraction q A≤1/2 := by
  have hl:=Real.log_neg hq hq1
  have hla:=Real.log_nonneg hA
  unfold decayFraction
  rw [div_le_iff₀ (by linarith : 0<2*(Real.log A-Real.log q))]
  linarith

lemma exp_interpolate {a x y θ : ℝ} (hx : a≤Real.exp x) (hy : a≤Real.exp y)
    (hθ : 0≤θ) (hθ1 : θ≤1) : a≤Real.exp ((1-θ)*x+θ*y) := by
  by_cases hxy : x≤y
  · exact hx.trans (Real.exp_le_exp.mpr (by nlinarith))
  · exact hy.trans (Real.exp_le_exp.mpr (by nlinarith [le_of_not_ge hxy]))

lemma power_entry_interpolate {P : Matrix ι ι ℂ} {q A η : ℝ}
    (hq : 0<q) (hq1 : q<1) (hA : 1≤A) (hη : 0≤η)
    (hn : ‖P‖≤q) (hw : WeightedRows P η A) (k : ℕ) (i j : ι) :
    ‖(P^k) i j‖≤(Real.exp (Real.log q/2))^k *
      Real.exp (-(decayFraction q A*η)*dist i j) := by
  have : Nonempty ι:=⟨i⟩
  have hn' : ‖(P^k) i j‖≤Real.exp ((k:ℝ)*Real.log q) := by
    rw [Real.exp_nat_mul,Real.exp_log hq]
    exact (entry_norm_le _ i j).trans ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg P) hn k))
  have hw' : ‖(P^k) i j‖≤Real.exp ((k:ℝ)*Real.log A-η*dist i j) := by
    have h:=weightedRows_entry (weightedRows_pow hη (by linarith : 0≤A) hw k) i j
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith : 0<A)]
    simpa only [neg_mul] using h
  have hθ:=decayFraction_pos hq hq1 hA
  have hθ1:=decayFraction_le_half hq hq1 hA
  have hh:=exp_interpolate hn' hw' hθ.le (by linarith : decayFraction q A≤1)
  have hl:=Real.log_neg hq hq1
  have hla:=Real.log_nonneg hA
  have ht : decayFraction q A*(Real.log A-Real.log q)=-Real.log q/2 := by
    unfold decayFraction
    field_simp [ne_of_gt (show 0<Real.log A-Real.log q by linarith)]
  have heq : (1-decayFraction q A)*((k:ℝ)*Real.log q)+
      decayFraction q A*((k:ℝ)*Real.log A-η*dist i j)=
      (k:ℝ)*(Real.log q/2)-(decayFraction q A*η)*dist i j := by
    nlinarith [ht]
  rw [heq,sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul] at hh
  simpa only [neg_mul] using hh


lemma inverse_entry_exponential_raw (H : Matrix ι ι ℂ) (hH : H.PosDef)
    {γ M η C : ℝ} (hγ : 0<γ) (hM : γ<M) (hη : 0≤η) (hC : 0≤C)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hw : WeightedRows H η C) (i j : ι) :
    ‖H⁻¹ i j‖≤(M*(1-Real.exp (Real.log (1-γ/M)/2)))⁻¹ *
      Real.exp (-(decayFraction (1-γ/M) (1+C/M)*η)*dist i j) := by
  have : Nonempty ι:=⟨i⟩
  have hm : 0<M:=hγ.trans hM
  let P : Matrix ι ι ℂ:=1-((M⁻¹:ℝ):ℂ) • H
  let q : ℝ:=1-γ/M
  let A : ℝ:=1+C/M
  let r : ℝ:=Real.exp (Real.log q/2)
  let E : ℝ:=Real.exp (-(decayFraction q A*η)*dist i j)
  have hq : 0<q:=by dsimp [q];rw [sub_pos,div_lt_one₀ hm];exact hM
  have hq1 : q<1:=by dsimp [q];have hh:=div_pos hγ hm;linarith
  have hA : 1≤A:=by dsimp [A];have hh:=div_nonneg hC hm.le;linarith
  have hr : 0<r:=Real.exp_pos _
  have hr1 : r<1:=by dsimp [r];rw [Real.exp_lt_one_iff];exact div_neg_of_neg_of_pos (Real.log_neg hq hq1) (by norm_num)
  have hPn : ‖P‖≤q:=step_norm_le H hH.isHermitian hγ hM hlo hhi
  have hPw : WeightedRows P η A:=weightedRows_step hm hw
  have hentry (k : ℕ) : ‖(P^k) i j‖≤r^k*E:=power_entry_interpolate hq hq1 hA hη hPn hPw k i j
  have hgeom (N : ℕ) : (∑k∈range N,r^k)≤(1-r)⁻¹ := by
    have he:=geom_sum_mul_neg r N
    have hp:=pow_nonneg hr.le N
    rw [←one_div]
    apply (le_div_iff₀ (by linarith : 0<1-r)).mpr
    simpa only [one_div] using (show (∑k∈range N,r^k)*(1-r)≤1 by linarith only [he,hp])
  have hfinite (N : ℕ) : ‖H⁻¹ i j‖≤M⁻¹*(1-r)⁻¹*E+q^N*γ⁻¹ := by
    have hinv : H*H⁻¹=1:=Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
    have hg : ((M⁻¹:ℝ):ℂ) • (∑k∈range N,P^k)=H⁻¹-P^N*H⁻¹ := by
      calc
        _=(∑k∈range N,P^k)*(1-P)*H⁻¹ := by
          simp only [P,sub_sub_cancel,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hinv,Matrix.mul_one]
        _=_:=by rw [geom_sum_mul_neg,sub_mul,one_mul]
    have he:=congrArg (fun X : Matrix ι ι ℂ=>X i j) hg
    simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.sub_apply,smul_eq_mul] at he
    have heq : H⁻¹ i j=((M⁻¹:ℝ):ℂ)*(∑k∈range N,(P^k) i j)+(P^N*H⁻¹) i j :=
      (eq_sub_iff_add_eq.mp he).symm
    have htail : ‖(P^N*H⁻¹) i j‖≤q^N*γ⁻¹ := by
      calc
        _≤‖P^N*H⁻¹‖:=entry_norm_le _ i j
        _≤‖P^N‖*‖H⁻¹‖:=norm_mul_le _ _
        _≤q^N*γ⁻¹:=mul_le_mul ((norm_pow_le P N).trans (pow_le_pow_left₀ (norm_nonneg P) hPn N))
          (inverse_norm_le H hH hγ hlo) (norm_nonneg _) (pow_nonneg hq.le N)
    rw [heq]
    calc
      _≤‖((M⁻¹:ℝ):ℂ)*(∑k∈range N,(P^k) i j)‖+‖(P^N*H⁻¹) i j‖:=norm_add_le _ _
      _≤M⁻¹*(∑k∈range N,‖(P^k) i j‖)+q^N*γ⁻¹ := by
        apply add_le_add _ htail
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm.le)
      _≤M⁻¹*(∑k∈range N,r^k*E)+q^N*γ⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _=>hentry k)) (inv_nonneg.mpr hm.le)) le_rfl
      _=M⁻¹*(∑k∈range N,r^k)*E+q^N*γ⁻¹:=by rw [←sum_mul];ring
      _≤M⁻¹*(1-r)⁻¹*E+q^N*γ⁻¹:=add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgeom N) (inv_nonneg.mpr hm.le)) (show 0≤E from Real.exp_nonneg _)) le_rfl
  have ht : Tendsto (fun N : ℕ=>M⁻¹*(1-r)⁻¹*E+q^N*γ⁻¹) atTop
      (nhds (M⁻¹*(1-r)⁻¹*E)) := by
    have hp:=tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (hp.mul_const γ⁻¹)
  have hh:=ge_of_tendsto ht (Eventually.of_forall hfinite)
  simpa only [q,A,r,E,_root_.mul_inv_rev,mul_comm] using hh

lemma resolvent_prefactor_le {γ M : ℝ} (hγ : 0<γ) (hM : γ<M) :
    (M*(1-Real.exp (Real.log (1-γ/M)/2)))⁻¹≤2/γ := by
  have hm : 0<M:=hγ.trans hM
  let q : ℝ:=1-γ/M
  let r : ℝ:=Real.exp (Real.log q/2)
  have hq : 0<q:=by dsimp [q];rw [sub_pos,div_lt_one₀ hm];exact hM
  have hq1 : q<1:=by dsimp [q];have hh:=div_pos hγ hm;linarith
  have hr : 0<r:=Real.exp_pos _
  have hr1 : r<1:=by dsimp [r];rw [Real.exp_lt_one_iff];exact div_neg_of_neg_of_pos (Real.log_neg hq hq1) (by norm_num)
  have hr2 : r^2=q := by
    calc
      _=Real.exp (Real.log q/2+Real.log q/2):=by rw [Real.exp_add,pow_two]
      _=q:=by rw [show Real.log q/2+Real.log q/2=Real.log q by ring,Real.exp_log hq]
  have hid : γ=(M*(1-r))*(1+r) := by
    rw [show (M*(1-r))*(1+r)=M*(1-r^2) by ring,hr2]
    dsimp [q]
    field_simp
    ring
  have hsmall : γ/2≤M*(1-r) := by
    have hh:=mul_le_mul_of_nonneg_left (show 1+r≤2 by linarith) (show 0≤M*(1-r) by positivity)
    rw [←hid] at hh
    linarith
  have hh:=one_div_le_one_div_of_le (by positivity : 0<γ/2) hsmall
  change (M*(1-r))⁻¹≤2/γ
  calc
    _≤(γ/2)⁻¹:=by simpa only [one_div] using hh
    _=2/γ:=by field_simp

def inverseDecayRate (γ M η C : ℝ) : ℝ :=
  decayFraction (1-γ/M) (1+C/M)*η

lemma inverseDecayRate_pos {γ M η C : ℝ} (hγ : 0<γ) (hM : γ<M)
    (hη : 0<η) (hC : 0≤C) : 0 < inverseDecayRate γ M η C := by
  have hm : 0<M:=hγ.trans hM
  have hq : 0<1-γ/M:=by rw [sub_pos,div_lt_one₀ hm];exact hM
  have hq1 : 1-γ/M<1:=by have hh:=div_pos hγ hm;linarith
  have hA : 1≤1+C/M:=by have hh:=div_nonneg hC hm.le;linarith
  exact mul_pos (decayFraction_pos hq hq1 hA) hη

theorem inverse_entry_exponential (H : Matrix ι ι ℂ) (hH : H.PosDef)
    {γ M η C : ℝ} (hγ : 0<γ) (hM : γ<M) (hη : 0≤η) (hC : 0≤C)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hw : WeightedRows H η C) (i j : ι) :
    ‖H⁻¹ i j‖≤(2/γ)*Real.exp (-inverseDecayRate γ M η C*dist i j) := by
  exact (inverse_entry_exponential_raw H hH hγ hM hη hC hlo hhi hw i j).trans
    (mul_le_mul_of_nonneg_right (resolvent_prefactor_le hγ hM) (Real.exp_nonneg _))

theorem inverse_weighted_row (H : Matrix ι ι ℂ) (hH : H.PosDef)
    {γ M η C V : ℝ} (hγ : 0<γ) (hM : γ<M) (hη : 0≤η) (hC : 0≤C)
    (hlo : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v : ι → ℂ,quadratic H v≤M*(∑i,‖v i‖^2))
    (hw : WeightedRows H η C)
    (hvol : ∀i : ι, (∑j : ι,Real.exp (-(inverseDecayRate γ M η C/2)*dist i j))≤V) :
    WeightedRows H⁻¹ (inverseDecayRate γ M η C/2) ((2/γ)*V) := by
  intro i
  have he (j : ι) :
      Real.exp ((inverseDecayRate γ M η C/2)*dist i j)*‖H⁻¹ i j‖≤
      (2/γ)*Real.exp (-(inverseDecayRate γ M η C/2)*dist i j) := by
    calc
      _≤Real.exp ((inverseDecayRate γ M η C/2)*dist i j)*
        ((2/γ)*Real.exp (-inverseDecayRate γ M η C*dist i j)) :=
        mul_le_mul_of_nonneg_left (inverse_entry_exponential H hH hγ hM hη hC hlo hhi hw i j) (Real.exp_nonneg _)
      _=_:=by rw [mul_left_comm,←Real.exp_add];congr 2;ring
  calc
    _≤∑j,(2/γ)*Real.exp (-(inverseDecayRate γ M η C/2)*dist i j):=sum_le_sum (fun j _=>he j)
    _=(2/γ)*(∑j,Real.exp (-(inverseDecayRate γ M η C/2)*dist i j)):=by rw [mul_sum]
    _≤(2/γ)*V:=mul_le_mul_of_nonneg_left (hvol i) (by positivity)

omit [DecidableEq ι] in
/-- Spatial inverse estimates control arbitrary separated linear sources with
counting-sum norms. The support distance is only required where both source
coefficients are nonzero. -/
theorem bilinear_bound_of_entries (A : Matrix ι ι ℂ) {C η D : ℝ}
    (hC : 0≤C) (hη : 0≤η)
    (he : ∀i j,‖A i j‖≤C*Real.exp (-η*dist i j)) (v w : ι → ℂ)
    (hsep : ∀i j,v i≠0 → w j≠0 → D≤dist i j) :
    ‖star v ⬝ᵥ (A *ᵥ w)‖≤C*Real.exp (-η*D)*(∑i,‖v i‖)*(∑j,‖w j‖) := by
  have ht (i j : ι) :
      ‖star (v i)*(A i j*w j)‖≤(C*Real.exp (-η*D)*‖v i‖)*‖w j‖ := by
    by_cases hv : v i=0
    · simp only [hv,star_zero,zero_mul,norm_zero,mul_zero,le_refl]
    by_cases hw : w j=0
    · simp only [hw,mul_zero,norm_zero,le_refl]
    have hh : ‖A i j‖≤C*Real.exp (-η*D) := by
      exact (he i j).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hsep i j hv hw) (by linarith))) hC)
    simp only [norm_mul,norm_star]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (norm_nonneg (v i))) (norm_nonneg (w j))]
  have hform : star v ⬝ᵥ (A *ᵥ w)=∑i,∑j,star (v i)*(A i j*w j) := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,mul_sum]
  rw [hform]
  calc
    _≤∑i,∑j,‖star (v i)*(A i j*w j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun i _=>norm_sum_le _ _))
    _≤∑i,∑j,(C*Real.exp (-η*D)*‖v i‖)*‖w j‖ :=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>ht i j))
    _=C*Real.exp (-η*D)*(∑i,‖v i‖)*(∑j,‖w j‖) := by
      simp only [←mul_sum,←sum_mul]

#print axioms inverse_entry_exponential
#print axioms inverseDecayRate_pos
#print axioms inverse_weighted_row
#print axioms bilinear_bound_of_entries

end Mettapedia.ProbabilityTheory.LocalizedResolvent
