/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalPolynomial
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellFrame
/-!
# The continuous symbol of the generated Wilson conditional

The rooted 49-channel matrix retains all sixteen fine momentum aliases
and the soft average. Its finite-torus samples are exactly the actual
conditional matrices. Explicit unitary cell phases identify its value at
every real momentum with a compatible Cartan cell model, including all
resonances. It is continuous and coordinatewise 2*pi periodic.

At penalty four, the quadratic bounds are Gamma and 5, with
`Gamma = uniformConditionalRate 4 > 0`, before depth and real momentum.
The inverse polynomial of scale six has tail `(1-Gamma/6)^N/Gamma`.
For every positive accuracy, its degree is chosen before depth and
momentum, hence before sampling volume. Weighted Fourier moments of the
inverse or its polynomial and the curved covariant application remain
additional obligations. No nonlinear current-Haar reserve is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalSymbol
open StrongCouplingCrossing WilsonMaxwellBlock SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaussianAnalytic
open WilsonDyadicGeometry SU2WilsonAveragedGaussianPrecision

def aliasPoint (p : Fin 4→ℝ) (ε : Cell.Corner) : Fin 4→ℝ :=
  fun μ=>p μ/2+Real.pi*(ε μ).val

def phaseAt (p : Fin 4→ℝ) (ε : Cell.Corner) : ℂ :=
  ∏μ : Fin 4,(Circle.exp (p μ):ℂ)^((ε μ).val)

def flipEquiv (μ : Fin 4) : Cell.Corner≃Cell.Corner where
  toFun ε:=SU2WilsonAveragedFourier.flip ε μ
  invFun ε:=SU2WilsonAveragedFourier.flip ε μ
  left_inv ε:=flip_flip ε μ
  right_inv ε:=flip_flip ε μ

lemma aliasPoint_shift_phase (p : Fin 4→ℝ) (ε : Cell.Corner) (μ ν : Fin 4) :
    Circle.exp (aliasPoint (Function.update p μ (p μ+2*Real.pi)) ε ν)=
      Circle.exp (aliasPoint p (flipEquiv μ ε) ν) := by
  by_cases h : ν=μ
  · subst ν
    simp only [aliasPoint,Function.update_self,flipEquiv,Equiv.coe_fn_mk,
      SU2WilsonAveragedFourier.flip,Function.update_self]
    generalize he : ε μ = e
    fin_cases e
    · congr 1
      norm_num
      ring
    · norm_num
      rw [←Circle.exp_add]
      rw [show (p μ+2*Real.pi)/2+Real.pi=p μ/2+2*Real.pi by ring]
      exact Circle.exp_add_two_pi _
  · simp only [aliasPoint,flipEquiv,Equiv.coe_fn_mk,
      SU2WilsonAveragedFourier.flip,Function.update_of_ne h]

lemma aliasPoint_shift_precision (j : ℕ) (p : Fin 4→ℝ) (ε : Cell.Corner) (μ : Fin 4) :
    momentumPrecision j (aliasPoint (Function.update p μ (p μ+2*Real.pi)) ε)=
      momentumPrecision j (aliasPoint p (flipEquiv μ ε)) := by
  apply momentumPrecision_eq_of_phases
  intro ν
  have h := congrArg (fun z : Circle=>(z:ℂ)) (aliasPoint_shift_phase p ε μ ν)
  simpa only [Circle.coe_exp] using h

lemma aliasPoint_shift_phaseAt (p : Fin 4→ℝ) (ε δ : Cell.Corner) (μ : Fin 4) :
    phaseAt (aliasPoint (Function.update p μ (p μ+2*Real.pi)) ε) δ=
      phaseAt (aliasPoint p (flipEquiv μ ε)) δ := by
  unfold phaseAt
  apply prod_congr rfl
  intro ν _
  rw [aliasPoint_shift_phase]

/-- The full sixteen-alias prior in the rooted cell coordinates. -/
def aliasPrior (j : ℕ) (p : Fin 4→ℝ) : Matrix FreeCell FreeCell ℂ :=
  fun e f=>(1/16:ℂ)*∑ε : Cell.Corner,
    phaseAt (aliasPoint p ε) e.val.1*star (phaseAt (aliasPoint p ε) f.val.1)*
      momentumPrecision j (aliasPoint p ε) e.val.2 f.val.2

lemma aliasPrior_periodic (j : ℕ) (p : Fin 4→ℝ) (μ : Fin 4) :
    aliasPrior j (Function.update p μ (p μ+2*Real.pi))=aliasPrior j p := by
  ext e f
  unfold aliasPrior
  simp_rw [aliasPoint_shift_phaseAt,aliasPoint_shift_precision]
  exact congrArg (fun z : ℂ=>(1/16:ℂ)*z)
    (Equiv.sum_comp (flipEquiv μ) (fun ε : Cell.Corner=>
      phaseAt (aliasPoint p ε) e.val.1*star (phaseAt (aliasPoint p ε) f.val.1)*
        momentumPrecision j (aliasPoint p ε) e.val.2 f.val.2))


def torusPoint (n : ℕ) (p : Site 4 n) : Fin 4→ℝ :=
  fun μ=>2*Real.pi*((p μ).val/(n+3:ℝ))

lemma aliasMomentum_step_phase (n : ℕ) (p : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    momentumChar (doubleIndex n) (aliasMomentum n p ε) (step μ)=
      (Circle.exp (aliasPoint (torusPoint n p) ε μ):ℂ) := by
  rw [aliasMomentum_step]
  have he : aliasPoint (torusPoint n p) ε μ=
      Real.pi*((p μ).val/(n+3:ℝ))+(ε μ).val*Real.pi := by
    unfold aliasPoint torusPoint
    ring
  rw [he,Circle.exp_add,Circle.coe_mul,Circle.exp_natCast_mul,Circle.coe_pow]
  rw [show (Circle.exp Real.pi:ℂ)=(-1:ℂ) by rw [Circle.coe_exp,Complex.exp_pi_mul_I]]

lemma aliasMomentum_phaseAt (n : ℕ) (p : Site 4 n) (ε δ : Cell.Corner) :
    momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n δ)=
      phaseAt (aliasPoint (torusPoint n p) ε) δ := by
  rw [char_offset,phaseAt]
  apply prod_congr rfl
  intro μ _
  rw [aliasMomentum_step_phase]

lemma aliasPrior_torus (n j : ℕ) (p : Site 4 n) :
    aliasMatrix (momentumChar n p) (clearedPrecision (doubleIndex n) (fun _ _=>1) j)=
      aliasPrior j (torusPoint n p) := by
  ext e f
  rw [aliasMatrix_momentum,aliasPrior]
  refine congrArg (fun x : ℂ => (1/16:ℂ) * x) ?_
  apply sum_congr rfl
  intro ε _
  dsimp only
  rw [aliasMomentum_phaseAt,aliasMomentum_phaseAt]
  have hK := clearedPrecision_eq_momentumPrecision (doubleIndex n) j (fun _ _=>(1:ℂ))
    (by intros;simp) (by intros;simp)
    (momentumChar (doubleIndex n) (aliasMomentum n p ε)) (aliasPoint (torusPoint n p) ε)
    (fun μ=>by simpa only [one_pow,one_mul,Circle.coe_exp] using aliasMomentum_step_phase n p ε μ)
  rw [hK]


def coarseSeam (p : Fin 4→ℝ) (ε : Cell.Corner) (μ : Fin 4) : ℂ :=
  if ε μ=1 then (Circle.exp (p μ):ℂ) else 1

def blockSymbolL (p : Fin 4→ℝ) : (FreeCell→ℂ) →ₗ[ℂ] (Fin 4→ℂ) :=
  LinearMap.pi (fun μ=>(1/16:ℂ) • ∑ε : Cell.Corner,
    (profileL (ε,μ)+coarseSeam p ε μ • profileL (SU2WilsonAveragedFourier.flip ε μ,μ)))

def blockSymbol (p : Fin 4→ℝ) : Matrix (Fin 4) FreeCell ℂ := LinearMap.toMatrix' (blockSymbolL p)

lemma coarseSeam_periodic (p : Fin 4→ℝ) (ε : Cell.Corner) (μ ν : Fin 4) :
    coarseSeam (Function.update p μ (p μ+2*Real.pi)) ε ν=coarseSeam p ε ν := by
  unfold coarseSeam
  by_cases h : ν=μ
  · subst ν
    rw [Function.update_self,Circle.exp_add_two_pi]
  · rw [Function.update_of_ne h]

lemma blockSymbol_periodic (p : Fin 4→ℝ) (μ : Fin 4) :
    blockSymbol (Function.update p μ (p μ+2*Real.pi))=blockSymbol p := by
  simp only [blockSymbol,blockSymbolL,coarseSeam_periodic]

lemma blockSymbol_torus (n : ℕ) (p : Site 4 n) :
    cellBlockMatrix (momentumChar n p) (fun _=>1)=blockSymbol (torusPoint n p) := by
  unfold cellBlockMatrix blockSymbol
  congr 1
  unfold cellBlockL blockSymbolL
  refine congrArg (fun x : Fin 4 → ((FreeCell → ℂ) →ₗ[ℂ] ℂ) => LinearMap.pi x) ?_
  funext μ
  refine congrArg (fun x : (FreeCell → ℂ) →ₗ[ℂ] ℂ => (1/16:ℂ) • x) ?_
  apply sum_congr rfl
  intro ε _
  simp only [MaxwellAveragedBackground.cellPhase,one_pow,prod_const_one,one_smul,one_mul,
    wrap,coarseSeam,torusPoint,momentumChar_step_exp]

/-- The complete conditional symbol retains the full generated prior and soft averaging term. -/
def conditionalSymbol (j : ℕ) (δ : ℝ) (p : Fin 4→ℝ) : Matrix FreeCell FreeCell ℂ :=
  aliasPrior j p+(δ:ℂ) • ((blockSymbol p).conjTranspose*blockSymbol p)

lemma conditionalSymbol_periodic (j : ℕ) (δ : ℝ) (p : Fin 4→ℝ) (μ : Fin 4) :
    conditionalSymbol j δ (Function.update p μ (p μ+2*Real.pi))=conditionalSymbol j δ p := by
  simp only [conditionalSymbol,aliasPrior_periodic,blockSymbol_periodic]

lemma conditionalSymbol_torus (n j : ℕ) (δ : ℝ) (p : Site 4 n) :
    cellConditional (momentumChar n p) δ (fun _=>1)
      (clearedPrecision (doubleIndex n) (fun _ _=>1) j)=
        conditionalSymbol j δ (torusPoint n p) := by
  simp only [cellConditional,conditionalSymbol,aliasPrior_torus,blockSymbol_torus]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalSymbol
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalSymbol
open StrongCouplingCrossing WilsonMaxwellBlock SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaussianAnalytic
open WilsonDyadicGeometry SU2WilsonAveragedGaussianPrecision
open WilsonConditionalPolynomial WilsonConditionalCellFrame SU2WilsonAveragedCartanJets
open MaxwellAveragedBackground

def symbolRoots (p : Fin 4→ℝ) := circleRoots (fun μ=>p μ/2)
def halfPhase (p : Fin 4→ℝ) (μ : Fin 4) : ℂ := (Circle.exp (p μ/2):ℂ)
def cellFrame (p : Fin 4→ℝ) (e : FreeCell) : ℂ := cellPhase (halfPhase p) e.val.1

lemma symbolRoots_square (p : Fin 4→ℝ) (k : ℕ) (μ : Fin 4) :
    (symbolRoots p (k+1) μ)^2=symbolRoots p k μ := circleRoots_square _ _ _

lemma symbolRoots_fine (p : Fin 4→ℝ) (μ : Fin 4) :
    (symbolRoots p 1 μ:ℂ)^2=halfPhase p μ := by
  rw [←Circle.coe_pow,symbolRoots_square]
  simp [symbolRoots,circleRoots,halfPhase]

lemma norm_halfPhase (p : Fin 4→ℝ) (μ : Fin 4) : ‖halfPhase p μ‖=1 := Circle.norm_coe _
lemma norm_cellFrame (p : Fin 4→ℝ) (e : FreeCell) : ‖cellFrame p e‖=1 :=
  norm_cellPhase _ (norm_halfPhase p) _

lemma phaseAt_alias_split (p : Fin 4→ℝ) (ε δ : Cell.Corner) :
    phaseAt (aliasPoint p ε) δ=
      cellPhase (halfPhase p) δ * momentumChar (doubleIndex 0) (aliasMomentum 0 0 ε) (offset 0 δ) := by
  rw [phaseAt,cellPhase,aliasMomentum_offset,←prod_mul_distrib]
  apply prod_congr rfl
  intro μ _
  rw [←mul_pow]
  congr 1
  simp only [aliasPoint,halfPhase,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,
    mul_zero,Circle.exp_zero,Circle.coe_one,one_mul,Circle.exp_add,Circle.coe_mul]
  rw [mul_comm Real.pi _,Circle.exp_natCast_mul,Circle.coe_pow]
  rw [show (Circle.exp Real.pi:ℂ)=(-1:ℂ) by rw [Circle.coe_exp,Complex.exp_pi_mul_I]]

lemma twisted_precision_alias (j : ℕ) (p : Fin 4→ℝ) (ε : Cell.Corner) :
    clearedPrecision (doubleIndex 0) (fun k μ=>(symbolRoots p (k+1) μ:ℂ)) j
      (momentumChar (doubleIndex 0) (aliasMomentum 0 0 ε))=momentumPrecision j (aliasPoint p ε) := by
  apply clearedPrecision_eq_momentumPrecision
  · intros;exact Circle.norm_coe _
  · intro k μ
    exact_mod_cast symbolRoots_square p (k+1) μ
  · intro μ
    rw [symbolRoots_fine,aliasMomentum_step]
    simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,mul_zero,Circle.exp_zero,
      Circle.coe_one,one_mul,aliasPoint,halfPhase]
    rw [←Circle.coe_exp,Circle.exp_add,Circle.coe_mul,mul_comm Real.pi _,Circle.exp_natCast_mul,Circle.coe_pow]
    rw [show (Circle.exp Real.pi:ℂ)=(-1:ℂ) by rw [Circle.coe_exp,Complex.exp_pi_mul_I]]

lemma aliasPrior_frame (j : ℕ) (p : Fin 4→ℝ) (e f : FreeCell) :
    aliasPrior j p e f=cellFrame p e *
      aliasMatrix (1 : AddChar (Site 4 0) ℂ)
        (clearedPrecision (doubleIndex 0) (fun k μ=>(symbolRoots p (k+1) μ:ℂ)) j) e f * star (cellFrame p f) := by
  have hz : momentumChar 0 0=(1 : AddChar (Site 4 0) ℂ) := by
    apply char_ext_steps
    intro μ
    simp [momentumChar_step_exp]
  rw [←hz,aliasMatrix_momentum,aliasPrior]
  simp only [phaseAt_alias_split,twisted_precision_alias,star_mul,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro ε _
  dsimp only [cellFrame]
  ring


def unframeMatrix (p : Fin 4→ℝ) : Matrix FreeCell FreeCell ℂ :=
  Matrix.diagonal (fun e=>star (cellFrame p e))

lemma star_cellFrame (p : Fin 4→ℝ) (e : FreeCell) :
    star (cellFrame p e)=(cellFrame p e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←cast_norm_sq,norm_cellFrame]
  norm_num

lemma unframeMatrix_mulVec (p : Fin 4→ℝ) (v : FreeCell→ℂ) :
    unframeMatrix p *ᵥ v=fun e=>(cellFrame p e)⁻¹*v e := by
  funext e
  simp only [unframeMatrix,Matrix.mulVec_diagonal,star_cellFrame]

lemma unframeMatrix_mass (p : Fin 4→ℝ) (v : FreeCell→ℂ) :
    (∑e,‖(unframeMatrix p *ᵥ v) e‖^2)=∑e,‖v e‖^2 := by
  simp only [unframeMatrix_mulVec,norm_mul,norm_inv,norm_cellFrame,inv_one,one_mul]

lemma halfPhase_sq (p : Fin 4→ℝ) (μ : Fin 4) :
    (halfPhase p μ)^2=(Circle.exp (p μ):ℂ) := by
  simp only [halfPhase,←Circle.coe_pow,←Circle.exp_natCast_mul]
  congr 2
  norm_num
  ring

lemma seam_halfPhase (p : Fin 4→ℝ) (ε : Cell.Corner) (μ : Fin 4) :
    seam (halfPhase p) ε μ=coarseSeam p ε μ := by
  simp only [seam,coarseSeam,halfPhase_sq]

lemma blockSymbol_mulVec (p : Fin 4→ℝ) (v : FreeCell→ℂ) (μ : Fin 4) :
    (blockSymbol p *ᵥ v) μ=seamAverage (halfPhase p) (freeProfile v) μ := by
  rw [blockSymbol,LinearMap.toMatrix'_mulVec]
  simp only [blockSymbolL,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.add_apply,profileL_apply,smul_eq_mul,seamAverage,seam_halfPhase]

lemma blockSymbol_frame (p : Fin 4→ℝ) :
    blockSymbol p=cellBlockMatrix (1 : AddChar (Site 4 0) ℂ) (halfPhase p)*unframeMatrix p := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext μ
  rw [←Matrix.mulVec_mulVec,cellBlockMatrix_mulVec,cellBlockL_apply,unframeMatrix_mulVec]
  change _=cellBlock (1 : AddChar (Site 4 0) ℂ) (halfPhase p)
    (freeProfile (fun e=>(cellPhase (halfPhase p) e.val.1)⁻¹*v e)) μ
  rw [freeProfile_undoCellPhase,cellBlock_undoCellPhase _ (unit_ne_zero _ (norm_halfPhase p)),
    blockSymbol_mulVec]

lemma conditionalSymbol_frame (j : ℕ) (p : Fin 4→ℝ) :
    conditionalSymbol j 4 p=(unframeMatrix p).conjTranspose*
      currentCell 0 j (symbolRoots p) 1*unframeMatrix p := by
  have hp : aliasPrior j p=(unframeMatrix p).conjTranspose*
      aliasMatrix (1 : AddChar (Site 4 0) ℂ)
        (clearedPrecision (doubleIndex 0) (fun k μ=>(symbolRoots p (k+1) μ:ℂ)) j)*unframeMatrix p := by
    ext e f
    simp only [unframeMatrix,Matrix.diagonal_conjTranspose,Pi.star_apply,star_star,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact aliasPrior_frame j p e f
  simp only [currentCell,cellConditional,symbolRoots_fine,conditionalSymbol,hp,blockSymbol_frame,
    Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc]

lemma conditionalSymbol_bounds (j : ℕ) (p : Fin 4→ℝ) (v : FreeCell→ℂ) :
    SU2WilsonAveragedStiffness.uniformConditionalRate 4*(∑e,‖v e‖^2)≤
      Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.quadratic (conditionalSymbol j 4 p) v ∧
      Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.quadratic (conditionalSymbol j 4 p) v≤5*(∑e,‖v e‖^2) := by
  rw [conditionalSymbol_frame,Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.restricted_quadratic]
  have h := currentCell_bounds 0 j (symbolRoots p) (symbolRoots_square p) 1 (unframeMatrix p *ᵥ v)
  rwa [unframeMatrix_mass] at h


open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent SU2WilsonAveragedStiffness

lemma conditionalSymbol_posDef (j : ℕ) (p : Fin 4→ℝ) :
    (conditionalSymbol j 4 p).PosDef := by
  apply posDef_of_lower _ _ (uniformConditionalRate_pos (by norm_num : (0:ℝ)<4))
    (fun v=>(conditionalSymbol_bounds j p v).1)
  rw [conditionalSymbol_frame]
  exact Matrix.isHermitian_conjTranspose_mul_mul _
    (currentCell_posDef 0 j (symbolRoots p) (symbolRoots_square p) 1).isHermitian

lemma conditionalSymbol_polynomial_tail (j : ℕ) (p : Fin 4→ℝ) (N : ℕ) :
    ‖(conditionalSymbol j 4 p)⁻¹-inversePolynomial (conditionalSymbol j 4 p) 6 N‖≤
      cellRatio^N/uniformConditionalRate 4 := by
  have : Nonempty FreeCell := Fintype.card_pos_iff.mp (by rw [freeCell_card];norm_num)
  have hp := conditionalSymbol_posDef j p
  have hg := uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  have hlo (v : FreeCell→ℂ) := (conditionalSymbol_bounds j p v).1
  have hhi (v : FreeCell→ℂ) : quadratic (conditionalSymbol j 4 p) v≤6*(∑e,‖v e‖^2) :=
    (conditionalSymbol_bounds j p v).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg (fun _ _=>sq_nonneg _)))
  exact inverse_polynomial_tail _ hp hg hlo cellRatio_bounds.1.le
    (step_norm_le _ hp.isHermitian hg cellGap_lt_six hlo hhi) N

lemma exists_conditionalSymbol_polynomial_accuracy {ε : ℝ} (hε : 0<ε) :
    ∃N : ℕ,∀(j : ℕ)(p : Fin 4→ℝ),
      ‖(conditionalSymbol j 4 p)⁻¹-inversePolynomial (conditionalSymbol j 4 p) 6 N‖<ε := by
  have hg := uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (mul_pos hε hg) cellRatio_bounds.2
  exact ⟨N,fun j p=>(conditionalSymbol_polynomial_tail j p N).trans_lt ((div_lt_iff₀ hg).mpr hN)⟩


lemma momentumPrecision_coordinate_lipschitz (j : ℕ) (μ ν : Fin 4) (p : Fin 4→ℝ)
    (i : Fin 4) (s t : ℝ) :
    ‖momentumPrecision j (Function.update p i s) μ ν-momentumPrecision j (Function.update p i t) μ ν‖≤
      (10^10/(precisionRadius/2))*|s-t| := by
  have hd := contDiff_momentumPrecision_coordinate j p i μ ν
  have hb (x : ℝ) : ‖deriv (fun y : ℝ=>momentumPrecision j (Function.update p i y) μ ν) x‖≤10^10/(precisionRadius/2) := by
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      real_momentumPrecision_iteratedDeriv_bound j p i μ ν 1 x
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈(Set.univ : Set ℝ))=>hd.differentiable (by simp) x)
    (fun x _=>hb x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hh

lemma continuous_momentumPrecision (j : ℕ) (μ ν : Fin 4) :
    Continuous (fun p : Fin 4→ℝ=>momentumPrecision j p μ ν) :=
  Mettapedia.Analysis.PeriodicFourierLocalization.continuous_of_coordinate_lipschitz _
    (C:=10^10/(precisionRadius/2)) (by positivity [precisionRadius_pos])
    (momentumPrecision_coordinate_lipschitz j μ ν)

lemma continuous_aliasPoint (ε : Cell.Corner) : Continuous (fun p=>aliasPoint p ε) := by
  unfold aliasPoint
  fun_prop

lemma continuous_phaseAt (ε : Cell.Corner) : Continuous (fun p=>phaseAt p ε) := by
  unfold phaseAt
  simp only [Circle.coe_exp]
  fun_prop

lemma continuous_aliasPrior (j : ℕ) (e f : FreeCell) :
    Continuous (fun p=>aliasPrior j p e f) := by
  unfold aliasPrior
  refine Continuous.const_mul ?_ (1/16:ℂ)
  apply continuous_finsetSum
  intro ε _
  exact (((continuous_phaseAt _).comp (continuous_aliasPoint _)).mul
    (((continuous_phaseAt _).comp (continuous_aliasPoint _)).star)).mul
    ((continuous_momentumPrecision j e.val.2 f.val.2).comp (continuous_aliasPoint _))

lemma continuous_blockSymbol (μ : Fin 4) (e : FreeCell) :
    Continuous (fun p=>blockSymbol p μ e) := by
  simp only [blockSymbol,LinearMap.toMatrix'_apply,blockSymbolL,LinearMap.pi_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.add_apply,profileL_apply,smul_eq_mul]
  unfold coarseSeam
  simp only [Circle.coe_exp]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro ε _
  split_ifs <;> fun_prop

lemma continuous_conditionalSymbol (j : ℕ) (δ : ℝ) (e f : FreeCell) :
    Continuous (fun p=>conditionalSymbol j δ p e f) := by
  simp only [conditionalSymbol,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.conjTranspose_apply]
  apply (continuous_aliasPrior j e f).add
  refine Continuous.const_mul ?_ (δ:ℂ)
  apply continuous_finsetSum
  intro μ _
  exact (continuous_blockSymbol μ e).star.mul (continuous_blockSymbol μ f)

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalSymbol
