import Mettapedia.ProbabilityTheory.GaussianQuadraticSourceLocality
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSources
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration

/-!
# Spatial locality of retained Wilson Gaussian sources

The three scalar source rows per selected plaquette are the actual
identity-background Hessian rows of the nonlinear positive Wilson reference.
Their exact generated conditional Gaussian source produces a retained Schur
interaction. Its coefficient sum, exponentially weighted in the current
coarse circle metric, is bounded by `frozenSourceBudget*t*card T` at the
fixed spatial rate `min factorDecayRate conditionalInverseRate/1024`.
The same source interval `0 ≤ t ≤ WilsonKineticResponse.sourceRate` works
before every volume, selected set and prior Gaussian elimination depth.
All link pairs are included, including diagonal and overlapping pairs.

The source-space precision `I-t*C*H⁻¹*C*` has lower bound `1-t`. Resolvent
locality on this space avoids repeatedly degrading the sourced conditional
inverse. The actual Schur identity retains the produced quadratic source;
no Gaussian normalization or retained minimum is discarded.

The estimates concern the complete identity-background quadratic reference.
They do not prove a nonlinear Haar source bound, reference-normalizer
comparison, noncentral flat-background matching or a signed reserve for the
actual generated Wilson law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical ComplexOrder Matrix Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
open Finset Matrix MeasureTheory
open StrongCouplingCrossing WilsonDyadicGeometry WilsonKineticReference WilsonKineticLocality
open SU2WilsonAveragedResolvent
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedFourier SU2WilsonAveragedGaussianPrecision SU2WilsonAveragedGaussianAnalytic
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedGaussian
open SU2WilsonAveragedSchur SU2WilsonAveragedStiffness SU2WilsonAveragedConditionalLocality
open WilsonGaussianSources
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianQuadraticSourceLocality
open Mettapedia.ProbabilityTheory.LocalizedResolvent

abbrev curvatureMatrix (n : ℕ) : Matrix (Plaquette 4 n) (Link 4 n) ℂ := curlMatrix n (fun _=>1)

lemma curvatureMatrix_apply (n : ℕ) (p : Plaquette 4 n) (e : Link 4 n) :
    curvatureMatrix n p e=curvatureRow p (Pi.single e 1) := rfl

lemma curvatureMatrix_norm_le (n : ℕ) (p : Plaquette 4 n) (e : Link 4 n) :
    ‖curvatureMatrix n p e‖≤∑i : Fin 4,‖(Pi.single e (1:ℂ) : Link 4 n→ℂ) (linkAt p i)‖ := by
  rw [curvatureMatrix_apply,curvatureRow_apply]
  have h:=norm_curlAt_le (fun _ : Fin 4=>1) (by intro μ;norm_num)
    (Pi.single e 1) p.1 p.2.1.1 p.2.1.2
  simpa [Fin.sum_univ_four,linkAt,WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,
    MaxwellAveragedBackground.curlAt] using h

lemma basis_norm_le_one {n : ℕ} (e f : Link 4 n) : ‖(Pi.single e (1:ℂ) : Link 4 n→ℂ) f‖≤1 := by
  by_cases h : f=e <;> simp [h]

lemma curvatureMatrix_entry_le (n : ℕ) (p : Plaquette 4 n) (e : Link 4 n) :
    ‖curvatureMatrix n p e‖≤4 := by
  apply (curvatureMatrix_norm_le n p e).trans
  calc
    _≤∑_i : Fin 4,(1:ℝ) := sum_le_sum (fun i _=>basis_norm_le_one e (linkAt p i))
    _=4:=by simp

lemma curvatureMatrix_row_le (n : ℕ) (p : Plaquette 4 n) :
    (∑e,‖curvatureMatrix n p e‖)≤4 := by
  calc
    _≤∑e : Link 4 n,∑i : Fin 4,‖(Pi.single e (1:ℂ) : Link 4 n→ℂ) (linkAt p i)‖ :=
      sum_le_sum (fun e _=>curvatureMatrix_norm_le n p e)
    _=∑_i : Fin 4,(1:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [Pi.single_apply,apply_ite,norm_one,norm_zero]
      simp [eq_comm]
    _=4:=by simp

lemma curvatureMatrix_zero (n : ℕ) (p : Plaquette 4 n) (e : Link 4 n)
    (he : e∉support p) : curvatureMatrix n p e=0 := by
  have hn:=curvatureMatrix_norm_le n p e
  have hi (i : Fin 4) : linkAt p i≠e := by
    intro h
    exact he (mem_image.mpr ⟨i,mem_univ _,h⟩)
  simp only [Pi.single_apply,hi,ite_false,norm_zero,sum_const_zero] at hn
  exact norm_le_zero_iff.mp hn

lemma curvatureMatrix_weighted_row (n : ℕ) {η : ℝ} (hη : 0≤η) (p : Plaquette 4 n) :
    (∑e,Real.exp (η*dist (p.1,(0:Fin 4)) e)*‖curvatureMatrix n p e‖)≤4*Real.exp η := by
  have he (e : Link 4 n) :
      Real.exp (η*dist (p.1,(0:Fin 4)) e)*‖curvatureMatrix n p e‖≤
        Real.exp η*‖curvatureMatrix n p e‖ := by
    by_cases h : e∈support p
    · have hd:=support_distance_le_one p e h
      rw [dist_comm e (p.1,(0:Fin 4))] at hd
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd hη])) (norm_nonneg _)
    · rw [curvatureMatrix_zero n p e h,norm_zero,mul_zero,mul_zero]
  calc
    _≤∑e,Real.exp η*‖curvatureMatrix n p e‖ := sum_le_sum (fun e _=>he e)
    _=Real.exp η*(∑e,‖curvatureMatrix n p e‖) := by rw [mul_sum]
    _≤Real.exp η*4:=mul_le_mul_of_nonneg_left (curvatureMatrix_row_le n p) (Real.exp_nonneg _)
    _=_:=by ring

lemma curvatureMatrix_weighted_column (n : ℕ) {η : ℝ} (hη : 0≤η) (e : Link 4 n) :
    (∑p,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖curvatureMatrix n p e‖)≤256*Real.exp η := by
  let S:=(univ : Finset (Plaquette 4 n)).filter (fun p=>e∈support p)
  have hc : (S.card:ℝ)≤64 := by exact_mod_cast card_incident_le 4 n e
  have hs : (∑p,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖curvatureMatrix n p e‖)=
      ∑p∈S,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖curvatureMatrix n p e‖ := by
    symm
    apply sum_subset (subset_univ S)
    intro p _ hp
    have hn : e∉support p := by simpa only [S,mem_filter,mem_univ,true_and] using hp
    rw [curvatureMatrix_zero n p e hn,norm_zero,mul_zero]
  rw [hs]
  calc
    _≤∑_p∈S,4*Real.exp η := by
      apply sum_le_sum
      intro p hp
      have hd:=support_distance_le_one p e (mem_filter.mp hp).2
      have hw : Real.exp (η*dist e (p.1,(0:Fin 4)))≤Real.exp η :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd hη])
      exact (mul_le_mul hw (curvatureMatrix_entry_le n p e) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
    _=(S.card:ℝ)*(4*Real.exp η):=by simp
    _≤64*(4*Real.exp η):=mul_le_mul_of_nonneg_right hc (by positivity)
    _=_:=by ring



abbrev kernelBudget : ℝ := WilsonKineticResponse.kernelBudget

lemma kernelBudget_nonneg : 0≤kernelBudget := WilsonKineticResponse.kernelBudget_nonneg

lemma factor_weighted_entry (n j : ℕ) (μ ν : Fin 4) {η : ℝ} (hη : η≤factorDecayRate/2)
    (x y : Site 4 n) :
    Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖factorKernel n j μ ν x y‖≤
      80000*Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  calc
    _≤Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
        (80000*Real.exp (-factorDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) :=
      mul_le_mul_of_nonneg_left (factorKernel_exp_decay n j μ ν x y) (Real.exp_nonneg _)
    _=80000*Real.exp ((η-factorDecayRate)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      ring
    _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hη] : η-factorDecayRate≤ -(factorDecayRate/2)) dist_nonneg)) (by norm_num)

lemma site_exp_count (n : ℕ) {a : ℝ} (ha : 0<a) (x : Site 4 n) :
    (∑y : Site 4 n,Real.exp (-a*dist (x,(0:Fin 4)) (y,(0:Fin 4))))≤exponentialVolumeBound 4 a := by
  have h:=sum_exp_dist_le (n:=n) (by norm_num : 0<4) ha (x,(0:Fin 4))
  apply le_trans _ h
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun y _=>single_le_sum (fun μ _=>Real.exp_nonneg _) (mem_univ (0:Fin 4)))

lemma factor_weighted_row (n j : ℕ) (μ ν : Fin 4) {η : ℝ} (hη : η≤factorDecayRate/2)
    (x : Site 4 n) :
    (∑y : Site 4 n,Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖factorKernel n j μ ν x y‖)≤kernelBudget := by
  calc
    _≤∑y : Site 4 n,80000*Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
      sum_le_sum (fun y _=>factor_weighted_entry n j μ ν hη x y)
    _=80000*(∑y : Site 4 n,Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) := by rw [mul_sum]
    _≤kernelBudget:=mul_le_mul_of_nonneg_left (site_exp_count n (half_pos factorDecayRate_pos) x) (by norm_num)

lemma factor_weighted_column (n j : ℕ) (μ ν : Fin 4) {η : ℝ} (hη : η≤factorDecayRate/2)
    (y : Site 4 n) :
    (∑x : Site 4 n,Real.exp (η*dist (y,(0:Fin 4)) (x,(0:Fin 4)))*‖factorKernel n j μ ν x y‖)≤kernelBudget := by
  calc
    _≤∑x : Site 4 n,80000*Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
      apply sum_le_sum
      intro x _
      rw [dist_comm (y,(0:Fin 4)) (x,(0:Fin 4))]
      exact factor_weighted_entry n j μ ν hη x y
    _=80000*(∑x : Site 4 n,Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4)))) := by
      simp only [dist_comm (y,(0:Fin 4)),mul_sum]
    _≤kernelBudget:=mul_le_mul_of_nonneg_left (site_exp_count n (half_pos factorDecayRate_pos) y) (by norm_num)

def factorMatrixKernel (n j : ℕ) (b : Bool) : Matrix (Plaquette 4 n) (Plaquette 4 n) ℂ :=
  fun p q=>if q.2=p.2 then ((if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 q.1).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 q.1).re : ℝ):ℂ) else 0

lemma factorMatrixKernel_norm_le (n j : ℕ) (b : Bool) (p q : Plaquette 4 n) :
    ‖factorMatrixKernel n j b p q‖≤
      if q.2=p.2 then ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 q.1‖ else 0 := by
  by_cases h : q.2=p.2
  · cases b <;> simp only [factorMatrixKernel,h,ite_true,Bool.false_eq_true,ite_false,
      Complex.norm_real,Real.norm_eq_abs]
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  · simp only [factorMatrixKernel,h,ite_false,norm_zero,le_refl]

lemma factorMatrixKernel_weighted_row (n j : ℕ) (b : Bool) {η : ℝ}
    (hη : η≤factorDecayRate/2) (p : Plaquette 4 n) :
    (∑q,Real.exp (η*dist (p.1,(0:Fin 4)) (q.1,(0:Fin 4)))*‖factorMatrixKernel n j b p q‖)≤kernelBudget := by
  calc
    _≤∑q : Plaquette 4 n,Real.exp (η*dist (p.1,(0:Fin 4)) (q.1,(0:Fin 4)))*
        (if q.2=p.2 then ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 q.1‖ else 0) :=
      sum_le_sum (fun q _=>mul_le_mul_of_nonneg_left (factorMatrixKernel_norm_le n j b p q) (Real.exp_nonneg _))
    _=(∑y : Site 4 n,Real.exp (η*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖) := by
      simp [Fintype.sum_prod_type,mul_ite]
    _≤_:=factor_weighted_row n j _ _ hη p.1

lemma factorMatrixKernel_weighted_column (n j : ℕ) (b : Bool) {η : ℝ}
    (hη : η≤factorDecayRate/2) (q : Plaquette 4 n) :
    (∑p,Real.exp (η*dist (q.1,(0:Fin 4)) (p.1,(0:Fin 4)))*‖factorMatrixKernel n j b p q‖)≤kernelBudget := by
  calc
    _≤∑p : Plaquette 4 n,Real.exp (η*dist (q.1,(0:Fin 4)) (p.1,(0:Fin 4)))*
        (if q.2=p.2 then ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 q.1‖ else 0) :=
      sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left (factorMatrixKernel_norm_le n j b p q) (Real.exp_nonneg _))
    _=(∑x : Site 4 n,Real.exp (η*dist (q.1,(0:Fin 4)) (x,(0:Fin 4)))*
        ‖factorKernel n j q.2.1.1 q.2.1.2 x q.1‖) := by
      simp [Fintype.sum_prod_type,mul_ite]
    _≤_:=factor_weighted_column n j _ _ hη q.1

def factorMatrix (n j : ℕ) (b : Bool) : Matrix (Plaquette 4 n) (Link 4 n) ℂ :=
  LinearMap.toMatrix' (LinearMap.pi (fun p=>factorRow j p b))

lemma factorMatrix_eq (n j : ℕ) (b : Bool) :
    factorMatrix n j b=factorMatrixKernel n j b*curvatureMatrix n := by
  ext p e
  change factorRow j p b (Pi.single e 1)=_
  rw [factorRow_apply,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,factorMatrixKernel,curvatureMatrix_apply,
    curvatureRow_apply,ite_mul,zero_mul]
  simp

lemma factorMatrix_weighted_row (n j : ℕ) (b : Bool) {η : ℝ}
    (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (p : Plaquette 4 n) :
    (∑e,Real.exp (η*dist (p.1,(0:Fin 4)) e)*‖factorMatrix n j b p e‖)≤
      kernelBudget*(4*Real.exp η) := by
  rw [factorMatrix_eq]
  exact rectangular_weighted_mul (fun p : Plaquette 4 n=>(p.1,(0:Fin 4)))
    (fun p : Plaquette 4 n=>(p.1,(0:Fin 4))) id _ _ hη (by positivity)
    (factorMatrixKernel_weighted_row n j b hη2) (curvatureMatrix_weighted_row n hη) p

lemma factorMatrix_weighted_column (n j : ℕ) (b : Bool) {η : ℝ}
    (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (e : Link 4 n) :
    (∑p,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖factorMatrix n j b p e‖)≤
      (256*Real.exp η)*kernelBudget := by
  have h:=rectangular_weighted_mul (ι:=Plaquette 4 n) (κ:=Link 4 n) (τ:=Plaquette 4 n)
    id (fun p : Plaquette 4 n=>(p.1,(0:Fin 4))) (fun p : Plaquette 4 n=>(p.1,(0:Fin 4)))
    (curvatureMatrix n).conjTranspose (factorMatrixKernel n j b).conjTranspose hη kernelBudget_nonneg
    (by intro l;simpa only [Matrix.conjTranspose_apply,norm_star,id_eq] using curvatureMatrix_weighted_column n hη l)
    (by intro p;simpa only [Matrix.conjTranspose_apply,norm_star] using factorMatrixKernel_weighted_column n j b hη2 p) e
  simpa only [←Matrix.conjTranspose_mul,←factorMatrix_eq,Matrix.conjTranspose_apply,norm_star,id_eq] using h



def sourceRowBudget (η : ℝ) : ℝ := 4*Real.exp η*(Real.sqrt wilsonReserve+kernelBudget)
def sourceColumnBudget (η : ℝ) : ℝ := 256*Real.exp η*(Real.sqrt wilsonReserve+2*kernelBudget)
def sourceGramBudget (η : ℝ) : ℝ := sourceColumnBudget η*sourceRowBudget η

lemma sourceRowBudget_nonneg (η : ℝ) : 0≤sourceRowBudget η := by
  unfold sourceRowBudget
  positivity [kernelBudget_nonneg]
lemma sourceColumnBudget_nonneg (η : ℝ) : 0≤sourceColumnBudget η := by
  unfold sourceColumnBudget
  positivity [kernelBudget_nonneg]
lemma sourceGramBudget_nonneg (η : ℝ) : 0≤sourceGramBudget η :=
  mul_nonneg (sourceColumnBudget_nonneg η) (sourceRowBudget_nonneg η)

lemma selectedMatrix_entry {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (r : T×Fin 3) (e : Link 4 n) :
    selectedMatrix j T r e=if r.2=0 then (Real.sqrt wilsonReserve:ℂ)*curvatureMatrix n r.1.1 e
      else if r.2=1 then factorMatrix n j false r.1.1 e else factorMatrix n j true r.1.1 e := by
  change sourceRow j r.1.1 r.2 (Pi.single e 1)=_
  unfold sourceRow
  split_ifs <;> rfl

lemma selectedMatrix_weighted_row {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (r : T×Fin 3) :
    (∑e,Real.exp (η*dist (r.1.1.1,(0:Fin 4)) e)*‖selectedMatrix j T r e‖)≤sourceRowBudget η := by
  have hf : kernelBudget*(4*Real.exp η)≤sourceRowBudget η := by
    unfold sourceRowBudget
    nlinarith only [mul_nonneg (Real.exp_nonneg η) (Real.sqrt_nonneg wilsonReserve)]
  by_cases h0 : r.2=0
  · simp only [selectedMatrix_entry,h0,ite_true,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg wilsonReserve)]
    calc
      _=Real.sqrt wilsonReserve*(∑e,Real.exp (η*dist (r.1.1.1,(0:Fin 4)) e)*‖curvatureMatrix n r.1.1 e‖) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        ring
      _≤Real.sqrt wilsonReserve*(4*Real.exp η) :=
        mul_le_mul_of_nonneg_left (curvatureMatrix_weighted_row n hη r.1.1) (Real.sqrt_nonneg _)
      _≤sourceRowBudget η := by
        unfold sourceRowBudget
        nlinarith only [mul_nonneg (Real.exp_nonneg η) kernelBudget_nonneg]
  · by_cases h1 : r.2=1
    · simpa only [selectedMatrix_entry,h0,h1,show (1:Fin 3)≠0 by decide,ite_false,ite_true] using
        (factorMatrix_weighted_row n j false hη hη2 r.1.1).trans hf
    · simpa only [selectedMatrix_entry,h0,h1,ite_false] using
        (factorMatrix_weighted_row n j true hη hη2 r.1.1).trans hf

lemma selectedMatrix_weighted_column {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (e : Link 4 n) :
    (∑r : T×Fin 3,Real.exp (η*dist e (r.1.1.1,(0:Fin 4)))*‖selectedMatrix j T r e‖)≤sourceColumnBudget η := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,selectedMatrix_entry]
  norm_num only [Fin.isValue,ite_true,ite_false]
  simp only [show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide,ite_false,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg wilsonReserve)]
  let f:=fun p : Plaquette 4 n=>Real.exp (η*dist e (p.1,(0:Fin 4)))*
    (Real.sqrt wilsonReserve*‖curvatureMatrix n p e‖+
      ‖factorMatrix n j false p e‖+‖factorMatrix n j true p e‖)
  calc
    _=∑p : T,f p.1 := by
      apply sum_congr rfl
      intro p _
      dsimp only [f]
      ring
    _=∑p∈T,f p := Finset.sum_coe_sort (s:=T) (f:=f)
    _≤∑p : Plaquette 4 n,f p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>by dsimp only [f];positivity)
    _=Real.sqrt wilsonReserve*(∑p : Plaquette 4 n,
        Real.exp (η*dist e (p.1,(0:Fin 4)))*‖curvatureMatrix n p e‖)+
      (∑p : Plaquette 4 n,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖factorMatrix n j false p e‖)+
      (∑p : Plaquette 4 n,Real.exp (η*dist e (p.1,(0:Fin 4)))*‖factorMatrix n j true p e‖) := by
      dsimp only [f]
      simp only [mul_add,sum_add_distrib,Finset.mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _≤sourceColumnBudget η := by
      have hc:=mul_le_mul_of_nonneg_left (curvatureMatrix_weighted_column n hη e) (Real.sqrt_nonneg wilsonReserve)
      have hf:=factorMatrix_weighted_column n j false hη hη2 e
      have ht:=factorMatrix_weighted_column n j true hη hη2 e
      unfold sourceColumnBudget
      nlinarith only [hc,hf,ht]

lemma selectedGram_weighted_rows {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) :
    WeightedRows ((selectedMatrix j T).conjTranspose*selectedMatrix j T) η (sourceGramBudget η) := by
  have h:=gram_weighted_rows id (fun r : T×Fin 3=>(r.1.1.1,(0:Fin 4)))
    (selectedMatrix j T) hη (sourceRowBudget_nonneg η)
    (selectedMatrix_weighted_row j T hη hη2)
    (selectedMatrix_weighted_column j T hη hη2)
  simpa only [id_eq,sourceGramBudget,WeightedRows] using h

lemma rootSource_gram {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (rootSource j T).conjTranspose*rootSource j T=
      ((selectedMatrix j T).conjTranspose*selectedMatrix j T).submatrix (freeEdge n) (freeEdge n) := by
  rw [←restricted_eq_submatrix]
  simp only [rootSource,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma rootGram_weighted_rows (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (i : RootIndex n) :
    (∑k,Real.exp (η*dist (rootOrigin n i) (rootOrigin n k))*
      ‖((rootSource j T).conjTranspose*rootSource j T) i k‖)≤sourceGramBudget η := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  have h:=weightedRows_restrict (freeEdge n) (freeEdge_injective n) (rootOrigin_dist_le n) hη
    (selectedGram_weighted_rows j T hη hη2) i
  rw [←rootSource_gram] at h
  exact h



def sourceMetricRate : ℝ := min precisionRowRate (factorDecayRate/2)
lemma sourceMetricRate_pos : 0<sourceMetricRate := lt_min precisionRowRate_pos (half_pos factorDecayRate_pos)
lemma sourceMetricRate_le_factor : sourceMetricRate≤factorDecayRate/2 := min_le_right _ _
lemma sourceMetricRate_le_precision : sourceMetricRate≤precisionRowRate := min_le_left _ _

def tiltedInverseRate (t : ℝ) : ℝ :=
  inverseDecayRate ((1-t)*uniformConditionalRate 4) 6 sourceMetricRate
    (conditionalRowConstant+t*sourceGramBudget sourceMetricRate)

lemma tiltedInverseRate_pos {t : ℝ} (ht : 0≤t) (ht1 : t<1) : 0<tiltedInverseRate t := by
  apply inverseDecayRate_pos (mul_pos (sub_pos.mpr ht1) (uniformConditionalRate_pos (by norm_num))) _
    sourceMetricRate_pos (add_nonneg conditionalRowConstant_nonneg (mul_nonneg ht (sourceGramBudget_nonneg sourceMetricRate)))
  have h : (1-t)*uniformConditionalRate 4≤uniformConditionalRate 4 := by
    nlinarith only [mul_nonneg ht (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)).le]
  exact h.trans_lt uniformConditionalRate_lt_six

lemma conditional_weighted_rows (n j : ℕ) (i : RootIndex n) :
    (∑k,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖generatedConditional n j 4 (fun _ _=>1) i k‖)≤conditionalRowConstant := by
  have hA : WeightedRows (kineticPrecision (doubleIndex n) j) precisionRowRate precisionRowConstant := by
    intro e
    simpa only [kineticPrecision,Circle.coe_one,one_pow,precisionRowRate,precisionRowConstant] using
      generatedPrecision_weighted_row_le (doubleIndex n) (fun _ _=>1) (by intros;simp) j e
  have h:=conditional_weighted_row n (fun _=>1) (by intros;simp) _ hA i
  simpa only [conditional_identity,one_pow] using h

lemma conditional_source_lower (n j : ℕ) (a : RootIndex n→ℂ) :
    uniformConditionalRate 4*(∑i,‖a i‖^2)≤quadratic (generatedConditional n j 4 (fun _ _=>1)) a :=
  generated_conditional_lower (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp) a

lemma conditional_source_upper (n j : ℕ) (a : RootIndex n→ℂ) :
    quadratic (generatedConditional n j 4 (fun _ _=>1)) a≤6*(∑i,‖a i‖^2) := by
  have h:=generatedConditional_upper (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp) a
  norm_num only at h
  have hm : 0≤∑i,‖a i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  linarith only [h,hm]

theorem tiltedConditional_inverse_exponential (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (i k : RootIndex n) :
    ‖(tiltedPrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹ i k‖≤
      (2/((1-t)*uniformConditionalRate 4))*
        Real.exp (-tiltedInverseRate t*dist (rootOrigin n i) (rootOrigin n k)) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  apply tilted_inverse_exponential _ _
    (generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp))
    (uniformConditionalRate_pos (by norm_num)) uniformConditionalRate_lt_six
    sourceMetricRate_pos.le conditionalRowConstant_nonneg (sourceGramBudget_nonneg _) ht ht1
    (conditional_source_lower n j) (conditional_source_upper n j) (rootSource_domination n j T) _ _ i k
  · exact weightedRows_mono_rate _ sourceMetricRate_le_precision (conditional_weighted_rows n j)
  · exact rootGram_weighted_rows n j T sourceMetricRate_pos.le sourceMetricRate_le_factor



lemma rootSource_entry (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (r : T×Fin 3) (i : RootIndex n) :
    rootSource j T r i=selectedMatrix j T r (freeEdge n i) := by
  rw [rootSource,extendMatrix_eq,Matrix.mul_apply]
  simp [Matrix.submatrix_apply,Matrix.one_apply,mul_ite]

lemma rootSource_weighted_row (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (r : T×Fin 3) :
    (∑i,Real.exp (η*dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (rootOrigin n i))*
      ‖rootSource j T r i‖)≤sourceRowBudget η := by
  simp only [rootSource_entry]
  calc
    _≤∑i : RootIndex n,Real.exp (η*dist (r.1.1.1,(0:Fin 4)) (freeEdge n i))*
        ‖selectedMatrix j T r (freeEdge n i)‖ := by
      apply sum_le_sum
      intro i _
      have hd:=projectLink_dist_le n 1 (r.1.1.1,(0:Fin 4)) (freeEdge n i)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hη)) (norm_nonneg _)
    _=∑e∈univ.image (freeEdge n),Real.exp (η*dist (r.1.1.1,(0:Fin 4)) e)*‖selectedMatrix j T r e‖ := by
      rw [sum_image (freeEdge_injective n).injOn]
    _≤∑e : Link 4 (doubleIndex n),Real.exp (η*dist (r.1.1.1,(0:Fin 4)) e)*‖selectedMatrix j T r e‖ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)
    _≤_:=selectedMatrix_weighted_row j T hη hη2 r

def sourceInverseRate (t : ℝ) : ℝ:=
  min sourceMetricRate (min (conditionalInverseRate/2) (tiltedInverseRate t/2))

lemma sourceInverseRate_pos {t : ℝ} (ht : 0≤t) (ht1 : t<1) : 0<sourceInverseRate t :=
  lt_min sourceMetricRate_pos (lt_min (half_pos conditionalInverseRate_pos) (half_pos (tiltedInverseRate_pos ht ht1)))
lemma sourceInverseRate_le_metric (t : ℝ) : sourceInverseRate t≤sourceMetricRate := min_le_left _ _
lemma sourceInverseRate_le_original (t : ℝ) : sourceInverseRate t≤conditionalInverseRate/2 :=
  (min_le_right _ _).trans (min_le_left _ _)
lemma sourceInverseRate_le_tilt (t : ℝ) : sourceInverseRate t≤tiltedInverseRate t/2 :=
  (min_le_right _ _).trans (min_le_right _ _)

def inverseRowBudget : ℝ :=
  (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2)
def tiltedInverseRowBudget (t : ℝ) : ℝ :=
  (98/((1-t)*uniformConditionalRate 4))*exponentialVolumeBound 4 (tiltedInverseRate t/2)

lemma inverseRowBudget_nonneg : 0≤ inverseRowBudget := by
  have hg:=uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  unfold inverseRowBudget exponentialVolumeBound
  positivity
lemma tiltedInverseRowBudget_nonneg {t : ℝ} (ht1 : t<1) : 0≤tiltedInverseRowBudget t := by
  have hg:=mul_pos (sub_pos.mpr ht1) (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4))
  unfold tiltedInverseRowBudget exponentialVolumeBound
  positivity

lemma original_inverse_weighted_row (n j : ℕ) (t : ℝ) (i : RootIndex n) :
    (∑k,Real.exp (sourceInverseRate t*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖)≤ inverseRowBudget := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact weightedRows_mono_rate _ (sourceInverseRate_le_original t)
    (generatedConditional_identity_inverse_weighted_row n j) i

lemma tilted_inverse_weighted_row (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (i : RootIndex n) :
    (∑k,Real.exp (sourceInverseRate t*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(tiltedPrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹ i k‖)≤
      tiltedInverseRowBudget t := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have hT:=tiltedPrecision_posDef _ _ hp (rootSource_domination n j T) ht ht1
  have hg:=mul_pos (sub_pos.mpr ht1) (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4))
  have hM : (1-t)*uniformConditionalRate 4<6 := by
    have h : (1-t)*uniformConditionalRate 4≤uniformConditionalRate 4 := by
      nlinarith only [mul_nonneg ht (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)).le]
    exact h.trans_lt uniformConditionalRate_lt_six
  have hwH : WeightedRows (generatedConditional n j 4 (fun _ _=>1)) sourceMetricRate conditionalRowConstant :=
    weightedRows_mono_rate _ sourceMetricRate_le_precision (conditional_weighted_rows n j)
  have hwC : WeightedRows ((rootSource j T).conjTranspose*rootSource j T) sourceMetricRate
      (sourceGramBudget sourceMetricRate) :=
    rootGram_weighted_rows n j T sourceMetricRate_pos.le sourceMetricRate_le_factor
  have hR:=add_nonneg conditionalRowConstant_nonneg (mul_nonneg ht (sourceGramBudget_nonneg sourceMetricRate))
  have h:=inverse_weighted_row _ hT hg hM sourceMetricRate_pos.le hR
    (tilted_lower _ _ ht ht1 (conditional_source_lower n j) (rootSource_domination n j T))
    (tilted_upper _ _ ht (conditional_source_upper n j))
    (tilted_weighted_rows _ _ ht hwH hwC)
    (fun k=>root_exp_count (half_pos (tiltedInverseRate_pos ht ht1)) n (rootOrigin n k))
  have hd:=weightedRows_mono_rate _ (sourceInverseRate_le_tilt t) h i
  apply hd.trans_eq
  unfold tiltedInverseRowBudget
  ring

lemma rootBlockMatrix_entry_le (n : ℕ) (l : Link 4 n) (i : RootIndex n) :
    ‖rootBlockMatrix n (fun _=>1) l i‖≤1/2 := by
  have hm:=MaxwellAveragedBackgroundSoft.mass_block_le (fun _=>1) (by intros;simp)
    (extendL n (Pi.single i (1:ℂ)))
  have hx : MaxwellAveragedBackgroundSoft.mass (extendL n (Pi.single i (1:ℂ)))=1 := by
    change MaxwellAveragedBackgroundSoft.mass (SU2WilsonAveragedCartanJets.extendFree n (Pi.single i (1:ℂ)))=1
    rw [extend_mass,sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  rw [hx] at hm
  have he:=congrFun (rootBlockMatrix_mulVec n (fun _=>1) (Pi.single i (1:ℂ))) l
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,blockL_apply] at he
  have hb : ‖rootBlockMatrix n (fun _=>1) l i‖^2≤
      MaxwellAveragedBackgroundSoft.mass (MaxwellAveragedBackground.block (fun _=>1) (extendL n (Pi.single i (1:ℂ)))) := by
    rw [he]
    change ‖MaxwellAveragedBackground.block (fun _=>1) (extendL n (Pi.single i (1:ℂ))) l‖^2≤
      ∑k : Link 4 n,‖MaxwellAveragedBackground.block (fun _=>1) (extendL n (Pi.single i (1:ℂ))) k‖^2
    exact single_le_sum (f:=fun k : Link 4 n=>
      ‖MaxwellAveragedBackground.block (fun _=>1) (extendL n (Pi.single i (1:ℂ))) k‖^2)
      (fun _ _=>sq_nonneg _) (mem_univ l)
  nlinarith only [hb,hm,norm_nonneg (rootBlockMatrix n (fun _=>1) l i)]

def blockColumnBudget (η : ℝ) : ℝ:=
  Real.exp (2*(η+1))*exponentialVolumeBound 4 1/2
lemma blockColumnBudget_nonneg (η : ℝ) : 0≤blockColumnBudget η := by
  unfold blockColumnBudget exponentialVolumeBound
  positivity

lemma rootBlockMatrix_weighted_column (n : ℕ) {η : ℝ} (hη : 0≤η) (i : RootIndex n) :
    (∑l,Real.exp (η*dist (rootOrigin n i) l)*‖(rootBlockMatrix n (fun _=>1)).conjTranspose i l‖)≤
      blockColumnBudget η := by
  simp only [Matrix.conjTranspose_apply,norm_star]
  have he (l : Link 4 n) :
      Real.exp (η*dist (rootOrigin n i) l)*‖rootBlockMatrix n (fun _=>1) l i‖≤
        (Real.exp (2*(η+1))/2)*Real.exp (-dist (rootOrigin n i) l) := by
    by_cases hd : dist (rootOrigin n i) l≤2
    · have hw : Real.exp (η*dist (rootOrigin n i) l)≤
          Real.exp (2*(η+1))*Real.exp (-dist (rootOrigin n i) l) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hd (by linarith only [hη] : 0≤η+1)]
      calc
        _≤Real.exp (η*dist (rootOrigin n i) l)*(1/2) :=
          mul_le_mul_of_nonneg_left (rootBlockMatrix_entry_le n l i) (Real.exp_nonneg _)
        _≤(Real.exp (2*(η+1))*Real.exp (-dist (rootOrigin n i) l))*(1/2) :=
          mul_le_mul_of_nonneg_right hw (by norm_num)
        _=_:=by ring
    · have hz:=rootBlockMatrix_zero n (fun _=>1) l i (lt_of_not_ge hd)
      simp only [one_pow] at hz
      rw [hz,norm_zero,mul_zero]
      positivity
  calc
    _≤∑l : Link 4 n,(Real.exp (2*(η+1))/2)*Real.exp (-dist (rootOrigin n i) l) := sum_le_sum (fun l _=>he l)
    _=(Real.exp (2*(η+1))/2)*(∑l : Link 4 n,Real.exp (-dist (rootOrigin n i) l)) := by rw [mul_sum]
    _≤(Real.exp (2*(η+1))/2)*exponentialVolumeBound 4 1 :=
      mul_le_mul_of_nonneg_left (by simpa using sum_exp_dist_le (by norm_num : 0<4) (by norm_num : (0:ℝ)<1) (rootOrigin n i)) (by positivity)
    _=_:=by unfold blockColumnBudget;ring



/-- The actual quadratic interaction produced by the selected source. -/
def retainedSourceMatrix (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    Matrix (Link 4 n) (Link 4 n) ℂ :=
  eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)-sourcedCoarsePrecision n j T t

lemma retainedSourceMatrix_eq (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    retainedSourceMatrix n j T t=
      ((4:ℂ) • (1 : Matrix (Link 4 n) (Link 4 n) ℂ)-(4:ℂ)^2 •
        (rootBlockMatrix n (fun _=>1)*(generatedConditional n j 4 (fun _ _=>1))⁻¹*(rootBlockMatrix n (fun _=>1)).conjTranspose))-
      ((4:ℂ) • (1 : Matrix (Link 4 n) (Link 4 n) ℂ)-(4:ℂ)^2 •
        (rootBlockMatrix n (fun _=>1)*(tiltedPrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹*
          (rootBlockMatrix n (fun _=>1)).conjTranspose)) := by
  unfold retainedSourceMatrix sourcedCoarsePrecision eliminatedPrecision
  rw [sourcedConditional_identity,←conditional_identity n j]
  simp only [Complex.ofReal_ofNat]

lemma retainedSourceMatrix_quadratic (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ) :
    quadratic (retainedSourceMatrix n j T t) V/2=retainedMinimumShift n j T t V := by
  rw [retainedMinimumShift_eq_schur n j T ht ht1]
  simp only [retainedSourceMatrix,quadratic,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

/-- The same retained matrix represents all three physical tangent colors:
one neutral real field and one charged complex field. -/
theorem colorMinimumShift_retainedSource (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t : ℝ}
    (ht : 0≤t) (ht1 : t<1) (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    colorMinimumShift n j T t V=
      (quadratic (retainedSourceMatrix n j T t) (Mettapedia.ProbabilityTheory.GaussianQuadraticMoments.realEmbed V.1)+
        quadratic (retainedSourceMatrix n j T t) V.2)/2 := by
  rw [colorMinimumShift,←retainedSourceMatrix_quadratic n j T ht ht1 (Mettapedia.ProbabilityTheory.GaussianQuadraticMoments.realEmbed V.1),
    ←retainedSourceMatrix_quadratic n j T ht ht1 V.2]
  ring

def retainedSourceBudget (t : ℝ) : ℝ :=
  48*(sourceRowBudget (sourceInverseRate t))^2*inverseRowBudget*tiltedInverseRowBudget t*
    (blockColumnBudget (sourceInverseRate t))^2

lemma retainedSourceBudget_nonneg {t : ℝ} (ht1 : t<1) : 0≤retainedSourceBudget t := by
  unfold retainedSourceBudget
  positivity [inverseRowBudget_nonneg,tiltedInverseRowBudget_nonneg ht1]

/-- The produced retained quadratic source has an exponentially weighted
pair budget proportional to the selected plaquettes, not the full volume. -/
theorem retainedSourceMatrix_spatial_total (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    (∑e : Link 4 n,∑f : Link 4 n,Real.exp (sourceInverseRate t*dist e f)*
      ‖retainedSourceMatrix n j T t e f‖)≤retainedSourceBudget t*t*(T.card:ℝ) := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have hT:=tiltedPrecision_posDef _ _ hp (rootSource_domination n j T) ht ht1
  have hη:=(sourceInverseRate_pos ht ht1).le
  have hη2:=(sourceInverseRate_le_metric t).trans sourceMetricRate_le_factor
  have h:=schur_source_spatial_total (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T)
    (rootBlockMatrix n (fun _=>1)) 4 hp ht hT (rootOrigin n) (fun e : Link 4 n=>e)
    (fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4))) hη inverseRowBudget_nonneg
    (tiltedInverseRowBudget_nonneg ht1) (blockColumnBudget_nonneg _)
    (sourceRowBudget_nonneg _)
    (rootSource_weighted_row n j T hη hη2)
    (original_inverse_weighted_row n j t) (tilted_inverse_weighted_row n j T ht ht1)
    (rootBlockMatrix_weighted_column n hη)
  rw [retainedSourceMatrix_eq]
  apply h.trans_eq
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  unfold retainedSourceBudget
  ring



/-- The spatial rate fixed independently of the volume and Gaussian depth. -/
def frozenSpatialRate : ℝ := min factorDecayRate conditionalInverseRate/1024

def sourceCovarianceRate : ℝ := min factorDecayRate conditionalInverseRate/2

lemma sourceCovarianceRate_pos : 0<sourceCovarianceRate :=
  div_pos (lt_min factorDecayRate_pos conditionalInverseRate_pos) (by norm_num)

lemma frozenSpatialRate_pos : 0<frozenSpatialRate :=
  div_pos (lt_min factorDecayRate_pos conditionalInverseRate_pos) (by norm_num)

lemma sourceCovarianceRate_le_factor : sourceCovarianceRate≤factorDecayRate/2 :=
  div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

lemma sourceCovarianceRate_le_inverse : sourceCovarianceRate≤conditionalInverseRate/2 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

lemma sourceCovarianceRate_le_half : sourceCovarianceRate≤1/2 :=
  sourceCovarianceRate_le_factor.trans
    (div_le_div_of_nonneg_right WilsonKineticCalibration.factorDecayRate_le_one (by norm_num))

lemma frozenSpatialRate_le_source_eighth : frozenSpatialRate≤sourceCovarianceRate/8 := by
  unfold frozenSpatialRate sourceCovarianceRate
  have hh:=(lt_min factorDecayRate_pos conditionalInverseRate_pos).le
  linarith only [hh]

lemma rootSource_weighted_column (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {η : ℝ} (hη : 0≤η) (hη2 : η≤factorDecayRate/2) (i : RootIndex n) :
    (∑r : T×Fin 3,Real.exp (η*dist (rootOrigin n i) (projectLink n 1 (r.1.1.1,(0:Fin 4))))*
      ‖rootSource j T r i‖)≤sourceColumnBudget η := by
  simp only [rootSource_entry]
  apply le_trans _ (selectedMatrix_weighted_column j T hη hη2 (freeEdge n i))
  apply sum_le_sum
  intro r _
  have hd:=projectLink_dist_le n 1 (freeEdge n i) (r.1.1.1,(0:Fin 4))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hη)) (norm_nonneg _)

def sourceCovarianceBudget : ℝ := sourceRowBudget sourceCovarianceRate*inverseRowBudget*
  sourceColumnBudget sourceCovarianceRate

lemma sourceCovarianceBudget_nonneg : 0≤sourceCovarianceBudget := by
  unfold sourceCovarianceBudget
  exact mul_nonneg (mul_nonneg (sourceRowBudget_nonneg _) inverseRowBudget_nonneg) (sourceColumnBudget_nonneg _)

lemma sourceCovariance_weighted_row (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (r : T×Fin 3) :
    (∑s : T×Fin 3,Real.exp (sourceCovarianceRate*
      dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (projectLink n 1 (s.1.1.1,(0:Fin 4))))*
      ‖sourceCovariance (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) r s‖)≤
      sourceCovarianceBudget := by
  let x:=rootOrigin n
  let a:=fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4))
  have hI : ∀i,∑k,Real.exp (sourceCovarianceRate*dist (x i) (x k))*
      ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖≤ inverseRowBudget := by
    let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
    exact weightedRows_mono_rate _ sourceCovarianceRate_le_inverse
      (generatedConditional_identity_inverse_weighted_row n j)
  have hC:=rootSource_weighted_row n j T sourceCovarianceRate_pos.le sourceCovarianceRate_le_factor
  have hCol:=rootSource_weighted_column n j T sourceCovarianceRate_pos.le sourceCovarianceRate_le_factor
  have h:=rectangular_weighted_mul a x a (rootSource j T*(generatedConditional n j 4 (fun _ _=>1))⁻¹)
    (rootSource j T).conjTranspose sourceCovarianceRate_pos.le (sourceColumnBudget_nonneg _)
    (rectangular_weighted_mul a x x (rootSource j T) _ sourceCovarianceRate_pos.le inverseRowBudget_nonneg hC hI)
    (by intro i;simpa only [Matrix.conjTranspose_apply,norm_star] using hCol i) r
  exact h

lemma sourceGramBudget_energy_upper {η : ℝ} (hη : η≤1/2) :
    sourceGramBudget η≤12288*WilsonKineticResponse.energyUpper := by
  have he : Real.exp η*Real.exp η≤3 := by
    rw [←Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hη])).trans Real.exp_one_lt_three.le
  have hs : (Real.sqrt wilsonReserve)^2=wilsonReserve := Real.sq_sqrt wilsonReserve_pos.le
  have hc : 0≤(Real.sqrt wilsonReserve-kernelBudget)^2 := sq_nonneg _
  have hp : (Real.sqrt wilsonReserve+2*kernelBudget)*(Real.sqrt wilsonReserve+kernelBudget)≤
      4*(wilsonReserve+kernelBudget^2) := by nlinarith only [hs,hc,sq_nonneg kernelBudget]
  have hp0 : 0≤(Real.sqrt wilsonReserve+2*kernelBudget)*(Real.sqrt wilsonReserve+kernelBudget) := by
    positivity [kernelBudget_nonneg]
  have hh:=mul_le_mul he hp hp0 (by norm_num : (0:ℝ)≤3)
  unfold sourceGramBudget sourceColumnBudget sourceRowBudget WilsonKineticResponse.energyUpper
  change 256*Real.exp η*(Real.sqrt wilsonReserve+2*kernelBudget)*
    (4*Real.exp η*(Real.sqrt wilsonReserve+kernelBudget))≤12288*(wilsonReserve+kernelBudget^2)
  nlinarith only [hh]

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
lemma sourceRate_sourceCovariance_small :
    2*WilsonKineticResponse.sourceRate+WilsonKineticResponse.sourceRate^2*sourceCovarianceBudget≤1 := by
  have hσ:=WilsonKineticResponse.sourceRate_pos.le
  have hk:=SU2WilsonAveragedStability.localHistoryCoercivity_pos (by norm_num : (0:ℝ)<4)
  have hv:=WilsonKineticCalibration.exponentialVolumeBound_ge_one (half_pos factorDecayRate_pos)
  have hCE : 1≤WilsonKineticResponse.energyUpper := by
    unfold WilsonKineticResponse.energyUpper WilsonKineticResponse.kernelBudget
    have hl:=wilsonReserve_pos.le
    nlinarith only [hv,hl]
  have hσCE:=WilsonKineticResponse.sourceRate_mul_upper
  have hσk : WilsonKineticResponse.sourceRate≤SU2WilsonAveragedStability.localHistoryCoercivity 4/16 := by
    have hh:=mul_le_mul_of_nonneg_left hCE hσ
    linarith only [hh,hσCE]
  have hK : inverseRowBudget≤(10:ℝ)^200 := WilsonKineticCalibration.conditionalInverseRowBudget_upper
  have hg:=sourceGramBudget_energy_upper sourceCovarianceRate_le_half
  have hkU:=WilsonKineticCalibration.localHistoryCoercivity_upper
  have hσU : WilsonKineticResponse.sourceRate≤1/((16:ℝ)*(10:ℝ)^130) := by
    linarith only [hσk,hkU]
  have hσCEU : WilsonKineticResponse.sourceRate*WilsonKineticResponse.energyUpper≤
      1/((16:ℝ)*(10:ℝ)^130) := by linarith only [hσCE,hkU]
  have hg0:=sourceGramBudget_nonneg sourceCovarianceRate
  have h1:=mul_le_mul_of_nonneg_left hg hσ
  have h2:=mul_le_mul_of_nonneg_left h1 hσ
  have h3:=mul_le_mul_of_nonneg_right h2 inverseRowBudget_nonneg
  have hprod:=mul_le_mul hσU hσCEU (mul_nonneg hσ WilsonKineticResponse.energyUpper_pos.le)
    (by norm_num : (0:ℝ)≤1/(16*(10:ℝ)^130))
  have hprodK:=mul_le_mul hprod hK inverseRowBudget_nonneg (by norm_num : (0:ℝ)≤(1/(16*(10:ℝ)^130))*(1/(16*(10:ℝ)^130)))
  have hseed:=WilsonKineticResponse.sourceRate_le_seed
  unfold sourceCovarianceBudget sourceGramBudget at *
  nlinarith only [h3,hprodK,hseed]

lemma source_parameter_criterion {t : ℝ} (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate) :
    2*t+t^2*sourceCovarianceBudget≤1 := by
  have hsq:=pow_le_pow_left₀ ht htσ 2
  have hh:=mul_le_mul_of_nonneg_right hsq sourceCovarianceBudget_nonneg
  linarith only [hh,htσ,sourceRate_sourceCovariance_small]

lemma projected_site_exp_count (n : ℕ) {a : ℝ} (ha : 0<a) (l : Link 4 n) :
    (∑x : Site 4 (doubleIndex n),Real.exp (-a*dist l (projectLink n 1 (x,(0:Fin 4)))))≤
      16*exponentialVolumeBound 4 a := by
  have hs : (∑x : Site 4 (doubleIndex n),Real.exp (-a*dist l (projectLink n 1 (x,(0:Fin 4)))))=
      16*(∑x : Site 4 n,Real.exp (-a*dist l (x,(0:Fin 4)))) := by
    rw [←MaxwellAveragedBlock.sum_cells]
    simp only [projectLink,MaxwellAveragedBlock.halfLink_cellPoint,sum_const,card_univ,
      Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
    norm_num
  rw [hs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤16)
  apply le_trans _ (sum_exp_dist_le (n:=n) (by norm_num : 0<4) ha l)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun x _=>single_le_sum (fun μ _=>Real.exp_nonneg _) (mem_univ (0:Fin 4)))

lemma source_anchor_exp_count (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {a : ℝ} (ha : 0<a) (l : Link 4 n) :
    (∑r : T×Fin 3,Real.exp (-a*dist l (projectLink n 1 (r.1.1.1,(0:Fin 4)))))≤
      768*exponentialVolumeBound 4 a := by
  let f:=fun p : Plaquette 4 (doubleIndex n)=>Real.exp (-a*dist l (projectLink n 1 (p.1,(0:Fin 4))))
  have hp : (Fintype.card (Plane 4):ℝ)≤16 := by
    have hh:=Fintype.card_subtype_le (fun p : Fin 4×Fin 4=>p.1<p.2)
    norm_num only [Fintype.card_prod,Fintype.card_fin] at hh
    exact_mod_cast hh
  calc
    _=3*(∑p : T,f p.1) := by
      rw [Fintype.sum_prod_type]
      simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
      norm_num only [Nat.cast_ofNat]
    _≤3*(∑p : Plaquette 4 (doubleIndex n),f p) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤3)
      rw [Finset.sum_coe_sort]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>Real.exp_nonneg _)
    _=3*((Fintype.card (Plane 4):ℝ)*(∑x : Site 4 (doubleIndex n),
      Real.exp (-a*dist l (projectLink n 1 (x,(0:Fin 4)))))) := by
      simp only [Plaquette,Fintype.sum_prod_type,f,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
    _≤3*(16*(16*exponentialVolumeBound 4 a)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤3)
      exact mul_le_mul hp (projected_site_exp_count n ha l)
        (sum_nonneg (fun _ _=>Real.exp_nonneg _)) (by norm_num)
    _=_:=by ring

lemma sourcePrecision_weighted_row (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (r : T×Fin 3) :
    (∑s : T×Fin 3,Real.exp (sourceCovarianceRate*
      dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (projectLink n 1 (s.1.1.1,(0:Fin 4))))*
      ‖sourcePrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t r s‖)≤
      1+t*sourceCovarianceBudget := by
  let : PseudoMetricSpace (T×Fin 3):=PseudoMetricSpace.induced
    (fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4))) inferInstance
  have h1 : WeightedRows (1 : Matrix (T×Fin 3) (T×Fin 3) ℂ) sourceCovarianceRate 1 := by
    intro s
    simp only [Matrix.one_apply,apply_ite,norm_one,norm_zero,mul_one,mul_zero]
    rw [sum_ite_eq univ s]
    simp
  change (∑s : T×Fin 3,Real.exp (sourceCovarianceRate*dist r s)*
    ‖sourcePrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t r s‖)≤1+t*sourceCovarianceBudget
  have hS : WeightedRows (sourceCovariance (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T))
      sourceCovarianceRate sourceCovarianceBudget := sourceCovariance_weighted_row n j T
  have hh:=weightedRows_add h1 (weightedRows_smul _ (-(t:ℂ)) hS) r
  simpa only [sourcePrecision,sub_eq_add_neg,neg_smul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht] using hh

def sourcePrecisionRate (t : ℝ) : ℝ:=
  inverseDecayRate (1-t) 1 sourceCovarianceRate (1+t*sourceCovarianceBudget)

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
lemma sourcePrecisionRate_lower {t : ℝ} (ht : 0<t) (htσ : t≤WilsonKineticResponse.sourceRate) :
    sourceCovarianceRate/4≤sourcePrecisionRate t := by
  have ht1 : t<1 := htσ.trans_lt (WilsonKineticResponse.sourceRate_le_seed.trans_lt (by norm_num))
  have hA : 1≤2+t*sourceCovarianceBudget := by
    have hh:=mul_nonneg ht.le sourceCovarianceBudget_nonneg
    linarith only [hh]
  have hc:=source_parameter_criterion ht.le htσ
  have hf:=decayFraction_ge_quarter ht ht1 hA (by nlinarith only [hc] : t*(2+t*sourceCovarianceBudget)≤1)
  unfold sourcePrecisionRate inverseDecayRate
  simp only [div_one,sub_sub_cancel,←add_assoc,show (1:ℝ)+1=2 by norm_num]
  have hh:=mul_le_mul_of_nonneg_right hf sourceCovarianceRate_pos.le
  simpa only [one_div,mul_comm,←div_eq_mul_inv,add_assoc] using hh

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
lemma sourcePrecision_inverse_entry (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0<t) (htσ : t≤WilsonKineticResponse.sourceRate) (r s : T×Fin 3) :
    ‖(sourcePrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹ r s‖≤
      4*Real.exp (-(sourceCovarianceRate/4)*
        dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (projectLink n 1 (s.1.1.1,(0:Fin 4)))) := by
  let H:=generatedConditional n j 4 (fun _ _=>1)
  let C:=rootSource j T
  let : PseudoMetricSpace (T×Fin 3):=PseudoMetricSpace.induced
    (fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4))) inferInstance
  have hH : H.PosDef:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have hC:=rootSource_domination n j T
  have ht1 : t<1 := htσ.trans_lt (WilsonKineticResponse.sourceRate_le_seed.trans_lt (by norm_num))
  have hR:=sourcePrecision_posDef H C hH hC ht.le ht1
  have he:=inverse_entry_exponential (sourcePrecision H C t) hR (sub_pos.mpr ht1)
    (by linarith only [ht] : 1-t<1) sourceCovarianceRate_pos.le
    (by positivity [sourceCovarianceBudget_nonneg] : 0≤1+t*sourceCovarianceBudget)
    (fun v=>(sourcePrecision_bounds H C hH hC ht.le v).1)
    (fun v=>by simpa only [one_mul] using (sourcePrecision_bounds H C hH hC ht.le v).2)
    (sourcePrecision_weighted_row n j T ht.le) r s
  have hp : 2/(1-t)≤(4:ℝ) := by
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    have hh:=htσ.trans WilsonKineticResponse.sourceRate_le_seed
    linarith only [hh]
  apply he.trans
  apply mul_le_mul hp _ (Real.exp_nonneg _) (by norm_num)
  apply Real.exp_le_exp.mpr
  have hr:=sourcePrecisionRate_lower ht htσ
  change -sourcePrecisionRate t*dist r s≤-(sourceCovarianceRate/4)*dist r s
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr) dist_nonneg

def sourcePrecisionInverseBudget : ℝ:=3072*exponentialVolumeBound 4 (sourceCovarianceRate/8)

lemma sourcePrecisionInverseBudget_ge_one : 1≤sourcePrecisionInverseBudget := by
  have h:=WilsonKineticCalibration.exponentialVolumeBound_ge_one
    (div_pos sourceCovarianceRate_pos (by norm_num : (0:ℝ)<8))
  unfold sourcePrecisionInverseBudget
  linarith only [h]

lemma sourcePrecision_inverse_frozen_row (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate) (r : T×Fin 3) :
    (∑s : T×Fin 3,Real.exp (frozenSpatialRate*
      dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (projectLink n 1 (s.1.1.1,(0:Fin 4))))*
      ‖(sourcePrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹ r s‖)≤
      sourcePrecisionInverseBudget := by
  rcases eq_or_lt_of_le ht with rfl|htp
  · simp only [sourcePrecision,Complex.ofReal_zero,zero_smul,sub_zero,inv_one,Matrix.one_apply,
      apply_ite,norm_one,norm_zero,mul_one,mul_zero]
    rw [sum_ite_eq univ r]
    simpa only [dist_self,mul_zero,Real.exp_zero,mem_univ,ite_true] using sourcePrecisionInverseBudget_ge_one
  · have he (s : T×Fin 3) :
        Real.exp (frozenSpatialRate*dist (projectLink n 1 (r.1.1.1,(0:Fin 4)))
          (projectLink n 1 (s.1.1.1,(0:Fin 4))))*
          ‖(sourcePrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t)⁻¹ r s‖≤
        4*Real.exp (-(sourceCovarianceRate/8)*dist (projectLink n 1 (r.1.1.1,(0:Fin 4)))
          (projectLink n 1 (s.1.1.1,(0:Fin 4)))) := by
      apply le_trans (mul_le_mul_of_nonneg_left (sourcePrecision_inverse_entry n j T htp htσ r s) (Real.exp_nonneg _))
      rw [mul_left_comm,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤4)
      apply Real.exp_le_exp.mpr
      have hd : 0≤dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (projectLink n 1 (s.1.1.1,(0:Fin 4))) := dist_nonneg
      have hh:=mul_le_mul_of_nonneg_right frozenSpatialRate_le_source_eighth hd
      linarith only [hh]
    calc
      _≤∑s : T×Fin 3,4*Real.exp (-(sourceCovarianceRate/8)*dist (projectLink n 1 (r.1.1.1,(0:Fin 4)))
          (projectLink n 1 (s.1.1.1,(0:Fin 4)))) := sum_le_sum (fun s _=>he s)
      _=4*(∑s : T×Fin 3,Real.exp (-(sourceCovarianceRate/8)*dist (projectLink n 1 (r.1.1.1,(0:Fin 4)))
          (projectLink n 1 (s.1.1.1,(0:Fin 4))))) := by rw [mul_sum]
      _≤4*(768*exponentialVolumeBound 4 (sourceCovarianceRate/8)) := mul_le_mul_of_nonneg_left
        (source_anchor_exp_count n T (div_pos sourceCovarianceRate_pos (by norm_num : (0:ℝ)<8)) _) (by norm_num)
      _=_:=by unfold sourcePrecisionInverseBudget;ring

lemma frozenSpatialRate_le_factor : frozenSpatialRate≤factorDecayRate/2 := by
  unfold frozenSpatialRate
  have hp:=(lt_min factorDecayRate_pos conditionalInverseRate_pos).le
  have hl:=min_le_left factorDecayRate conditionalInverseRate
  linarith only [hp,hl]

lemma frozenSpatialRate_le_inverse : frozenSpatialRate≤conditionalInverseRate/2 := by
  unfold frozenSpatialRate
  have hp:=(lt_min factorDecayRate_pos conditionalInverseRate_pos).le
  have hl:=min_le_right factorDecayRate conditionalInverseRate
  linarith only [hp,hl]

/-- A fixed coefficient budget for the retained source in the fixed spatial norm. -/
def frozenSourceBudget : ℝ :=
  48*(sourceRowBudget frozenSpatialRate)^2*inverseRowBudget^2*
    (blockColumnBudget frozenSpatialRate)^2*sourcePrecisionInverseBudget

lemma frozenSourceBudget_nonneg : 0≤frozenSourceBudget := by
  unfold frozenSourceBudget
  have hS : 0≤sourcePrecisionInverseBudget := (by norm_num : (0:ℝ)≤1).trans sourcePrecisionInverseBudget_ge_one
  positivity

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
/-- The same fixed source and spatial rates work at every volume and prior
Gaussian depth. The bound includes diagonal and overlapping coefficients. -/
theorem retainedSourceMatrix_frozen_spatial_total (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t : ℝ}
    (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate) :
    (∑e : Link 4 n,∑f : Link 4 n,Real.exp (frozenSpatialRate*dist e f)*
      ‖retainedSourceMatrix n j T t e f‖)≤frozenSourceBudget*t*(T.card:ℝ) := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have ht1 : t<1 := htσ.trans_lt (WilsonKineticResponse.sourceRate_le_seed.trans_lt (by norm_num))
  have hI : ∀i,∑k,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖≤ inverseRowBudget := by
    let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
    exact weightedRows_mono_rate _ frozenSpatialRate_le_inverse
      (generatedConditional_identity_inverse_weighted_row n j)
  have hS : 0≤sourcePrecisionInverseBudget := (by norm_num : (0:ℝ)≤1).trans sourcePrecisionInverseBudget_ge_one
  have h:=schur_source_precision_spatial_total (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T)
    (rootBlockMatrix n (fun _=>1)) 4 hp (rootSource_domination n j T) ht ht1 (rootOrigin n)
    (fun e : Link 4 n=>e) (fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4)))
    frozenSpatialRate_pos.le inverseRowBudget_nonneg hS (blockColumnBudget_nonneg _) (sourceRowBudget_nonneg _)
    (rootSource_weighted_row n j T frozenSpatialRate_pos.le frozenSpatialRate_le_factor) hI
    (sourcePrecision_inverse_frozen_row n j T ht htσ) (rootBlockMatrix_weighted_column n frozenSpatialRate_pos.le)
  rw [retainedSourceMatrix_eq]
  apply h.trans_eq
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  unfold frozenSourceBudget
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
