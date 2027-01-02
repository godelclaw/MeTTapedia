import Mettapedia.ProbabilityTheory.FiniteRangeLogDet
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedResolvent
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPressure
/-!
# Local Gaussian entropy and weighted rows for the actual Wilson tangent

At each fixed depth, positive constants precede volume and every
compatible constant Cartan root family. The full actual charged matrix
retains all independent coordinates and every intermediate mismatch.
Its matrix logarithm has exponential decay in the existing ancestor-cell
coarse torus metric, with the same explicit depth-dependent spatial rate
as its inverse. All near and coincident coordinates are included.

The degree-N logarithm approximation has operator-norm error
q^(N+1)/(1-q) and depends only on actual rows within radius 4N.
Its trace difference approximates the complete charged Haar entropy
coefficient with error per coarse site at most
2*m_j*q^(N+1)/(1-q), m_j=49*(16^(j+1)-1)/15. This tends to zero uniformly
in volume: the truncation length is chosen before volume and background.
The actual nonlinear Haar limit is identified at each fixed finite volume;
no finite-temperature threshold before volume is asserted.

The exact spatial distribution of all independent coordinates gives
weighted row sums for the inverse and matrix logarithm. The weight rate
is half the entry-decay rate and the bounds are m_j*C times the existing
four-dimensional exponential-volume constant. Depth dependence remains
explicit. These Gaussian locality statements do not prove determinant
ordering, flat-phase cancellation, curvature-relative nonlinear entropy,
large-field suppression, or the full normalized stability gate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset Matrix Filter
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedGaussian SU2WilsonAveragedResolvent
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedPressure
open Mettapedia.ProbabilityTheory Mettapedia.ProbabilityTheory.FiniteRangeLogDet
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent

def entropyTruncation (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle) (N : ℕ) : ℝ:=
  truncation (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) (jointUpper α+jointRate α j) N-
    truncation (gramMatrix n j α (fun _ _=>1)) (jointUpper α+jointRate α j) N

def entropyTail (α : ℝ) (j N : ℕ) : ℝ:=
  2*(noiseMultiplicity j:ℝ)*(jointDecayFactor α j)^(N+1)/(1-jointDecayFactor α j)

def logPrefactor (α : ℝ) (j : ℕ) : ℝ:=
  (jointDecayFactor α j)⁻¹*(|Real.log (jointUpper α+jointRate α j)|+(1-jointDecayFactor α j)⁻¹)

lemma logPrefactor_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<logPrefactor α j := by
  have hq:=jointDecayFactor_bounds hα j
  unfold logPrefactor
  exact mul_pos (inv_pos.mpr hq.1) (add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr (sub_pos.mpr hq.2)))

lemma stepFactor_eq {α : ℝ} (hα : 0<α) (j : ℕ) :
    1-jointRate α j/(jointUpper α+jointRate α j)=jointDecayFactor α j := by
  have hp:=add_pos (jointUpper_pos hα.le) (jointRate_pos hα j)
  unfold jointDecayFactor
  field_simp [hp.ne']
  ring

lemma upper_slack {α : ℝ} (hα : 0<α) (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (a : NoiseIndex n j → ℂ) :
    quadratic (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) a≤
      (jointUpper α+jointRate α j)*(∑i,‖a i‖^2) := by
  apply (gram_upper hα.le n j _ (fun k μ=>(b k μ).norm_coe) a).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (jointRate_pos hα j).le)
    (sum_nonneg (fun _ _=>sq_nonneg _))

lemma gram_log_remainder {α : ℝ} (hα : 0<α) (j N n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    ‖cfc Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ)))-
      logPolynomial (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) (jointUpper α+jointRate α j) N‖≤
      (jointDecayFactor α j)^(N+1)/(1-jointDecayFactor α j) := by
  have hm : jointRate α j<jointUpper α+jointRate α j:=by
    have h:=jointUpper_pos hα.le;linarith only [h]
  simpa only [stepFactor_eq hα j] using
    log_remainder_norm _ (gramMatrix_posDef hα n j b hb) (jointRate_pos hα j) hm
      (gram_lower hα n j b hb) (upper_slack hα n j b) N

theorem gram_log_exponential {α : ℝ} (hα : 0<α) (j n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (i k : NoiseIndex n j) :
    ‖cfc Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) i k‖≤
      logPrefactor α j*
        Real.exp (-jointDecayRate α j*dist (origin n j i) (origin n j k)) := by
  let : PseudoMetricSpace (NoiseIndex n j):=PseudoMetricSpace.induced (origin n j) inferInstance
  have hm : jointRate α j<jointUpper α+jointRate α j:=by
    have h:=jointUpper_pos hα.le;linarith only [h]
  have h:=log_entry_exponential _ (gramMatrix_posDef hα n j b hb) (jointRate_pos hα j) hm
    (by norm_num : (0:ℝ)<4) (gram_lower hα n j b hb) (upper_slack hα n j b)
    (show FiniteRange (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) 4 from gramMatrix_range n j α _) i k
  rw [stepFactor_eq hα j] at h
  change ‖cfc Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) i k‖≤
    _*Real.exp ((Real.log (jointDecayFactor α j)/4)*dist (origin n j i) (origin n j k)) at h
  simpa only [logPrefactor,jointDecayRate,neg_div,neg_neg] using h

theorem entropy_truncation_error {α : ℝ} (hα : 0<α) (j N n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    |(Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re-
        Real.log (gramMatrix n j α (fun _ _=>1)).det.re)-entropyTruncation n j α b N|≤
      entropyTail α j N*(Fintype.card (Site 4 n):ℝ) := by
  have hm : jointRate α j<jointUpper α+jointRate α j:=by
    have h:=jointUpper_pos hα.le;linarith only [h]
  have hi:=gramMatrix_posDef hα n j (fun _ _=>1) (by intros;simp)
  have h:=logdet_ratio_truncation_error _ _ (gramMatrix_posDef hα n j b hb) hi
    (jointRate_pos hα j) hm (gram_lower hα n j b hb) (upper_slack hα n j b)
    (gram_lower hα n j (fun _ _=>1) (by intros;simp)) (upper_slack hα n j (fun _ _=>1)) N
  simp only [Circle.coe_one,stepFactor_eq hα j] at h
  have he : 2*(Fintype.card (NoiseIndex n j):ℝ)*(jointDecayFactor α j)^(N+1)/(1-jointDecayFactor α j)=
      entropyTail α j N*(Fintype.card (Site 4 n):ℝ) := by
    rw [card_noise,Nat.cast_mul]
    unfold entropyTail
    ring
  simpa only [entropyTruncation,he] using h

lemma entropyTail_tendsto {α : ℝ} (hα : 0<α) (j : ℕ) :
    Tendsto (entropyTail α j) atTop (𝓝 (0:ℝ)) := by
  change Tendsto (fun N : ℕ=>entropyTail α j N) atTop (𝓝 (0:ℝ))
  have hp:=tendsto_pow_atTop_nhds_zero_of_lt_one (jointDecayFactor_bounds hα j).1.le
    (jointDecayFactor_bounds hα j).2
  have h : Tendsto (fun N : ℕ=>2*(noiseMultiplicity j:ℝ)*((jointDecayFactor α j)^N*jointDecayFactor α j)/
      (1-jointDecayFactor α j)) atTop (𝓝 (2*(noiseMultiplicity j:ℝ)*(0*jointDecayFactor α j)/(1-jointDecayFactor α j))):=
    (tendsto_const_nhds.mul (hp.mul_const _)).div_const _
  simpa only [entropyTail,pow_succ,zero_mul,mul_zero,zero_div] using h

theorem exists_uniform_entropy_truncation {α : ℝ} (hα : 0<α) (j : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃N : ℕ,∀n (b : ℕ → Fin 4 → Circle) (_hb : ∀k μ,(b (k+1) μ)^2=b k μ),
      |(Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re-
          Real.log (gramMatrix n j α (fun _ _=>1)).det.re)-entropyTruncation n j α b N|≤
        ε*(Fintype.card (Site 4 n):ℝ) := by
  obtain ⟨N,hN⟩:=((tendsto_order.mp (entropyTail_tendsto hα j)).2 ε hε).exists
  refine ⟨N,fun n b hb=>(entropy_truncation_error hα j N n b hb).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg _)

theorem entropy_mark_local (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle) (N : ℕ)
    (K : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ) (i : NoiseIndex n j)
    (he : ∀x,dist (origin n j i) (origin n j x)≤4*(N:ℝ) →
      ∀y,gramMatrix n j α (fun k μ=>(b k μ:ℂ)) x y=K x y) :
    logPolynomial (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) (jointUpper α+jointRate α j) N i i=
      logPolynomial K (jointUpper α+jointRate α j) N i i := by
  let : PseudoMetricSpace (NoiseIndex n j):=PseudoMetricSpace.induced (origin n j) inferInstance
  have hr : FiniteRange (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) 4:=gramMatrix_range n j α _
  have hp:=step_range _ (jointUpper α+jointRate α j) (by norm_num : (0:ℝ)≤4) hr
  have hs : ∀x,dist i x≤(N:ℝ)*4 →∀y,
      FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) (jointUpper α+jointRate α j) x y=
        FiniteRangeLogDet.step K (jointUpper α+jointRate α j) x y := by
    intro x hx y
    have hh:=he x (by change dist (origin n j i) (origin n j x)≤(N:ℝ)*4 at hx;linarith only [hx]) y
    simp only [FiniteRangeLogDet.step,Matrix.sub_apply,Matrix.smul_apply,hh]
  simp only [logPolynomial,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply]
  refine congrArg₂ (fun x y : ℂ => x - y) rfl ?_
  apply sum_congr rfl
  intro k hk
  rw [pow_row_eq_of_local_rows _ _ (by norm_num : (0:ℝ)≤4) hp i N hs (k+1)
    (Nat.succ_le_of_lt (mem_range.mp hk)) i]

open SU2WilsonAveragedFourier WilsonBlockGauge WilsonMaxwellBlock SU2WilsonAveragedRooted

def projectSite (n : ℕ) : (j : ℕ) → Site 4 (scaleIndex n j) → Site 4 n
  | 0,x=>x
  | j+1,x=>projectSite n j (lowerSite x)

lemma projectLink_fst (n : ℕ) : ∀j (e : Link 4 (scaleIndex n j)),
    (projectLink n j e).1=projectSite n j e.1 := by
  intro j
  induction j with
  | zero=>intro e;rfl
  | succ j ih=>
    intro e
    change (projectLink n j (halfLink e)).1=projectSite n j (lowerSite e.1)
    rw [ih]
    rfl

lemma sum_projectSite (n : ℕ) (f : Site 4 n → ℝ) :
    ∀j,(∑x : Site 4 (scaleIndex n j),f (projectSite n j x))=(16:ℝ)^j*∑x,f x := by
  intro j
  induction j with
  | zero=>simp only [projectSite,pow_zero,one_mul];rfl
  | succ j ih=>
    change (∑x : Site 4 (doubleIndex (scaleIndex n j)),f (projectSite n j (lowerSite x)))=_
    rw [←MaxwellAveragedBlock.sum_cells]
    simp only [lowerSite_cellPoint,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,←mul_sum]
    rw [ih,pow_succ]
    ring

lemma root_origin_sum (n j : ℕ) (f : Site 4 n → ℝ) :
    (∑i : RootIndex (scaleIndex n j),f ((projectLink n (j+1) (freeEdge (scaleIndex n j) i)).1))=
      49*(16:ℝ)^j*∑x,f x := by
  rw [←Equiv.sum_comp (rootCellEquiv (scaleIndex n j)).symm]
  simp only [Fintype.sum_prod_type]
  have hpoint (x : Site 4 (scaleIndex n j)) (e : FreeCell) :
      (projectLink n (j+1) (freeEdge (scaleIndex n j)
        ((rootCellEquiv (scaleIndex n j)).symm (x,e)))).1=projectSite n j x := by
    rw [projectLink_fst]
    change projectSite n j (lowerSite (freeEdge (scaleIndex n j)
      ((rootCellEquiv (scaleIndex n j)).symm (x,e))).1)=_
    have h:=congrArg Prod.fst ((rootCellEquiv (scaleIndex n j)).apply_symm_apply (x,e))
    change lowerSite (freeEdge (scaleIndex n j) ((rootCellEquiv (scaleIndex n j)).symm (x,e))).1=x at h
    rw [h]
  simp_rw [hpoint]
  simp only [sum_const,card_univ,freeCell_card,nsmul_eq_mul,←mul_sum]
  rw [sum_projectSite]
  ring

lemma sum_origin_sites (n : ℕ) (f : Site 4 n → ℝ) :
    ∀j,(∑i : NoiseIndex n j,f ((origin n j i).1))=(noiseMultiplicity j:ℝ)*∑x,f x := by
  intro j
  induction j with
  | zero=>exact (root_origin_sum n 0 f).trans (by simp only [pow_zero,mul_one,noiseMultiplicity,Nat.cast_ofNat])
  | succ j ih=>
    rw [sum_noise_succ n j]
    change (∑i : NoiseIndex n j,f ((origin n j i).1))+
      (∑i : RootIndex (scaleIndex n (j+1)),f ((projectLink n (j+2) (freeEdge (scaleIndex n (j+1)) i)).1))=_
    rw [ih,root_origin_sum]
    simp only [noiseMultiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

lemma sum_exp_origins {a : ℝ} (ha : 0<a) (n j : ℕ) (l : Link 4 n) :
    (∑i : NoiseIndex n j,Real.exp (-a*dist l (origin n j i)))≤
      (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 a := by
  have hd (e : Link 4 n) : dist l e=dist l (e.1,0) := by
    rw [dist_link_eq,dist_link_eq]
    rfl
  simp_rw [hd]
  change (∑i : NoiseIndex n j,(fun x : Site 4 n=>Real.exp (-a*dist l (x,0))) ((origin n j i).1))≤_
  rw [sum_origin_sites n (fun x : Site 4 n=>Real.exp (-a*dist l (x,0))) j]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs : (∑x : Site 4 n,Real.exp (-a*dist l (x,0)))≤∑e : Link 4 n,Real.exp (-a*dist l e) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro x _
    exact single_le_sum (fun μ _=>(Real.exp_pos _).le) (mem_univ (0:Fin 4))
  exact hs.trans (sum_exp_dist_le (by decide : 0<4) ha l)

lemma weighted_row_bound (n j : ℕ) (A : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ)
    {C η : ℝ} (hC : 0≤C) (hη : 0<η)
    (hA : ∀i k,‖A i k‖≤C*Real.exp (-η*dist (origin n j i) (origin n j k)))
    (i : NoiseIndex n j) :
    (∑k,Real.exp ((η/2)*dist (origin n j i) (origin n j k))*‖A i k‖)≤
      C*(noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (η/2) := by
  calc
    _≤∑k,Real.exp ((η/2)*dist (origin n j i) (origin n j k))*
      (C*Real.exp (-η*dist (origin n j i) (origin n j k))):=
        sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hA i k) (Real.exp_pos _).le)
    _=C*(∑k,Real.exp (-(η/2)*dist (origin n j i) (origin n j k))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      ring
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left (sum_exp_origins (by linarith : 0<η/2) n j (origin n j i)) hC
      simpa only [mul_assoc] using h

theorem gram_inverse_weighted_row {α : ℝ} (hα : 0<α) (j n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (i : NoiseIndex n j) :
    (∑k,Real.exp ((jointDecayRate α j/2)*dist (origin n j i) (origin n j k))*
      ‖(gramMatrix n j α (fun k μ=>(b k μ:ℂ)))⁻¹ i k‖)≤
      (jointRate α j*jointDecayFactor α j)⁻¹*(noiseMultiplicity j:ℝ)*
        exponentialVolumeBound 4 (jointDecayRate α j/2) :=
  weighted_row_bound n j _ (inv_nonneg.mpr (mul_nonneg (jointRate_pos hα j).le (jointDecayFactor_bounds hα j).1.le))
    (jointDecayRate_pos hα j) (gram_inverse_exponential hα j n b hb) i

theorem gram_log_weighted_row {α : ℝ} (hα : 0<α) (j n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (i : NoiseIndex n j) :
    (∑k,Real.exp ((jointDecayRate α j/2)*dist (origin n j i) (origin n j k))*
      ‖cfc Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) i k‖)≤
      logPrefactor α j*
        (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (jointDecayRate α j/2) := by
  apply weighted_row_bound n j _ _ (jointDecayRate_pos hα j) (gram_log_exponential hα j n b hb) i
  exact (logPrefactor_pos hα j).le

theorem exists_uniform_haar_entropy_truncation {α : ℝ} (hα : 0<α) (j : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃N : ℕ,∀n (b : ℕ → Fin 4 → Circle) (_hb : ∀k μ,(b (k+1) μ)^2=b k μ),
      ∃D : ℝ,
        Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α
          (SU2WilsonAveragedCartanJets.circleFamily n b 0)) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 D) ∧
        |D-entropyTruncation n j α b N|≤ε*(Fintype.card (Site 4 n):ℝ) := by
  obtain ⟨N,hN⟩:=exists_uniform_entropy_truncation hα j hε
  refine ⟨N,fun n b hb=>⟨_,tendsto_generatedFreeEnergy_det hα n j b hb,hN n b hb⟩⟩

lemma volumeBound_pos {a : ℝ} (ha : 0<a) : 0<exponentialVolumeBound 4 a := by
  have hx : Real.exp (-(a/4))<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha (by norm_num)))
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have hp : 0<(1-Real.exp (-(a/4)))⁻¹:=inv_pos.mpr (sub_pos.mpr hx)
  positivity

theorem exists_volume_uniform_weighted_rows {α : ℝ} (hα : 0<α) (j : ℕ) :
    ∃η Cinv Clog : ℝ,0<η ∧ 0<Cinv ∧ 0<Clog ∧
      ∀n (b : ℕ → Fin 4 → Circle) (_hb : ∀k μ,(b (k+1) μ)^2=b k μ) (i : NoiseIndex n j),
        (∑k,Real.exp (η*dist (origin n j i) (origin n j k))*
          ‖(gramMatrix n j α (fun k μ=>(b k μ:ℂ)))⁻¹ i k‖)≤Cinv ∧
        (∑k,Real.exp (η*dist (origin n j i) (origin n j k))*
          ‖cfc Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) i k‖)≤Clog := by
  have hη : 0<jointDecayRate α j/2:=div_pos (jointDecayRate_pos hα j) (by norm_num)
  have hm : (0:ℝ)<noiseMultiplicity j:=by exact_mod_cast noiseMultiplicity_pos j
  have hv:=volumeBound_pos hη
  refine ⟨jointDecayRate α j/2,
    (jointRate α j*jointDecayFactor α j)⁻¹*(noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (jointDecayRate α j/2),
    logPrefactor α j*(noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (jointDecayRate α j/2),hη,?_,?_,?_⟩
  · exact mul_pos (mul_pos (inv_pos.mpr (mul_pos (jointRate_pos hα j) (jointDecayFactor_bounds hα j).1)) hm) hv
  · exact mul_pos (mul_pos (logPrefactor_pos hα j) hm) hv
  · intro n b hb i
    exact ⟨gram_inverse_weighted_row hα j n b hb i,gram_log_weighted_row hα j n b hb i⟩

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality
