/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceIntegerPaths

/-!
# The full covariant conditional principal operator

Fourier extraction identifies every sixteen-alias prior coefficient with
the fine precision coefficient at the corresponding corner displacement,
with normalization one. The actual block derivative has two-term rows;
its counting Gram is the exact finite coefficient soft filter at every
background. The full conditional principal is the restricted complete
fine precision plus four times that averaging Gram.

This principal operator keeps the ordered transports. Its agreement with
a positive curl/factor Gram at curved backgrounds needs a quantitative
ordering estimate, supplied in WilsonKineticCurlGram.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalPrior
open Finset Matrix Filter
open scoped Classical Topology
open StrongCouplingCrossing WilsonMaxwellBlock WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedRooted
open SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedGaussianPrecision WilsonKineticWinding
open WilsonConditionalSymbol WilsonConditionalInverse WilsonReferenceIntegerPaths
open Mettapedia.Analysis.PeriodicFourierLocalization UnitAddTorus
open Mettapedia.Analysis.PeriodicFourierAlgebra
open Mettapedia.Analysis.FiniteFourierLocalization

lemma precision_phase_invariant (j : ℕ) (μ ν : Fin 4) (p q : Fin 4→ℝ)
    (h : torusQuotient p=torusQuotient q) :
    momentumPrecision j (fun i=>2*Real.pi*p i) μ ν=
      momentumPrecision j (fun i=>2*Real.pi*q i) μ ν := by
  apply angular_periodic_quotient_eq (fun p=>momentumPrecision j p μ ν) _ p q h
  intro p i
  simpa only [Function.update_eq_self] using (momentumPrecision_coordinate_periodic j p i μ ν) (p i)

def torusPrecision (j : ℕ) (μ ν : Fin 4) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p=>momentumPrecision j (fun i=>2*Real.pi*p i) μ ν)
    ((continuous_momentumPrecision j μ ν).comp (by fun_prop)) (precision_phase_invariant j μ ν)

lemma realLift_torusPrecision (j : ℕ) (μ ν : Fin 4) (p : Fin 4→ℝ) :
    realLift (torusPrecision j μ ν) p=momentumPrecision j p μ ν := by
  unfold realLift torusPrecision
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=
    torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,torusDescend_coe]
  congr 2
  funext i
  field_simp

def precisionCoefficient (j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) : ℂ :=
  mFourierCoeff (torusPrecision j μ ν) k

lemma prior_phase_invariant (j : ℕ) (e f : FreeCell) (p q : Fin 4→ℝ)
    (h : torusQuotient p=torusQuotient q) :
    aliasPrior j (fun i=>2*Real.pi*p i) e f=aliasPrior j (fun i=>2*Real.pi*q i) e f :=
  angular_periodic_quotient_eq (fun p=>aliasPrior j p e f)
    (fun p i=>congrFun (congrFun (aliasPrior_periodic j p i) e) f) p q h

def torusPrior (j : ℕ) (e f : FreeCell) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p=>aliasPrior j (fun i=>2*Real.pi*p i) e f)
    ((continuous_aliasPrior j e f).comp (by fun_prop)) (prior_phase_invariant j e f)

lemma realLift_torusPrior (j : ℕ) (e f : FreeCell) (p : Fin 4→ℝ) :
    realLift (torusPrior j e f) p=aliasPrior j p e f := by
  unfold realLift torusPrior
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=
    torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,torusDescend_coe]
  congr 2
  funext i
  field_simp

def priorCoefficient (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) : ℂ :=
  mFourierCoeff (torusPrior j e f) k

lemma prior_entry_multiCoefficient (n j : ℕ) (x y : Site 4 n) (e f : FreeCell) :
    rootRestriction n (clearedPrecision (doubleIndex n) (fun _ _=>1) j)
      ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      multiCoefficient (2*Real.pi) (n+3) 3 (fun i=>y i-x i)
        (fun p=>aliasPrior j p e f) 0 := by
  rw [matrix_entry_of_modes n _ _ (rootRestriction_mode n _)]
  have hc : Fintype.card (Site 4 n)=(n+3)^4 := by simp [Site]
  unfold multiCoefficient
  rw [hc,Nat.cast_pow]
  rw [←Equiv.sum_comp (momentumEquiv n)]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change momentumChar n p x*star (momentumChar n p y)*
    aliasMatrix (momentumChar n p) (clearedPrecision (doubleIndex n) (fun _ _=>1) j) e f=_
  rw [momentumChar_pair,aliasPrior_torus]
  have he : (fun i : Fin 4=>(0:Fin 4→ℝ) i+mesh (2*Real.pi) (n+3)*(p i).val)=torusPoint n p := by
    funext i
    simp only [torusPoint,Pi.zero_apply,zero_add,mesh]
    push_cast
    ring
  rw [he]

lemma gridCoefficient_prior_entry (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    gridCoefficient n (torusPrior j e f) k=
      rootRestriction n (clearedPrecision (doubleIndex n) (fun _ _=>1) j)
        ((rootCellEquiv n).symm (0,e)) ((rootCellEquiv n).symm (WilsonKineticWinding.residue n k,f)) := by
  rw [gridCoefficient_eq_multi,prior_entry_multiCoefficient]
  simp only [Pi.zero_apply,sub_zero]
  have he : realLift (torusPrior j e f)=(fun p=>aliasPrior j p e f) :=
    funext (realLift_torusPrior j e f)
  rw [he]
  rfl


lemma rootRestriction_entry (n : ℕ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ→Matrix (Fin 4) (Fin 4) ℂ)
    (x y : Site 4 n) (e f : FreeCell) :
    rootRestriction n K ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      multiplier (doubleIndex n) K (cellPoint x e.val.1,e.val.2) (cellPoint y f.val.1,f.val.2) := by
  simp only [rootRestriction,restricted_eq_submatrix,Matrix.submatrix_apply,freeEdge_rootCell]

lemma gridCoefficient_prior_fine (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    gridCoefficient n (torusPrior j e f) k=
      gridCoefficient (doubleIndex n) (torusPrecision j e.val.2 f.val.2)
        (cellDisplacement e.val.1 f.val.1 k) := by
  rw [gridCoefficient_prior_entry,rootRestriction_entry]
  rw [multiplier_cleared_eq_multiCoefficient (doubleIndex n) j (fun _ _=>1)
    (by intros;simp) (by intros;simp) 0 (by intros;simp)]
  rw [gridCoefficient_eq_multi]
  have he : realLift (torusPrecision j e.val.2 f.val.2)=
      (fun p=>momentumPrecision j p e.val.2 f.val.2) := funext (realLift_torusPrecision j e.val.2 f.val.2)
  rw [he]
  congr 1
  have h:=cellPoint_add_displacement (0 : Site 4 n) e.val.1 f.val.1 k
  rw [zero_add] at h
  funext i
  rw [←h]
  simp only [Pi.add_apply,add_sub_cancel_left,residue]

lemma tendsto_doubleIndex : Tendsto doubleIndex atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ=>n) _ tendsto_id
  intro n
  unfold doubleIndex
  omega

/-- The continuous sixteen-alias coefficient is exactly the fine coefficient at the
signed corner displacement. The normalization is one, with every alias retained. -/
theorem priorCoefficient_fine (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    priorCoefficient j e f k=
      precisionCoefficient j e.val.2 f.val.2 (cellDisplacement e.val.1 f.val.1 k) := by
  have h:=tendsto_gridCoefficient (torusPrior j e f) k
  have h':=(tendsto_gridCoefficient (torusPrecision j e.val.2 f.val.2)
    (cellDisplacement e.val.1 f.val.1 k)).comp tendsto_doubleIndex
  simp only [Function.comp_def,←gridCoefficient_prior_fine] at h'
  exact tendsto_nhds_unique h h'


lemma gridCoefficient_precision_entry (n j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) :
    gridCoefficient n (torusPrecision j μ ν) k=
      multiplier n (clearedPrecision n (fun _ _=>1) j) (0,μ) (residue n k,ν) := by
  rw [multiplier_cleared_eq_multiCoefficient n j (fun _ _=>1)
    (by intros;simp) (by intros;simp) 0 (by intros;simp),gridCoefficient_eq_multi]
  simp only [Pi.zero_apply,sub_zero]
  rw [show realLift (torusPrecision j μ ν)=(fun p=>momentumPrecision j p μ ν) from
    funext (realLift_torusPrecision j μ ν)]
  rfl

lemma gridPrecisionCoefficient_exp_decay (n j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖gridCoefficient n (torusPrecision j μ ν) k‖≤(2*10^10)*
      Real.exp (-precisionDecayRate*((k i:ZMod (n+3)).valMinAbs.natAbs:ℝ)) := by
  rw [gridCoefficient_precision_entry]
  apply (multiplier_cleared_entry_exp_decay n j (fun _ _=>1) (by intros;simp)
    (by intros;simp) (0,μ) (residue n k,ν)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr precisionDecayRate_pos.le)
  simpa only [residue,Pi.zero_apply,sub_zero] using coordinate_le_link_dist n 0 (residue n k) μ ν i

lemma precisionCoefficient_exp_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖precisionCoefficient j μ ν k‖≤(2*10^10)*Real.exp (-precisionDecayRate*(k i).natAbs) := by
  apply le_of_tendsto (tendsto_gridCoefficient (torusPrecision j μ ν) k).norm
  filter_upwards [eventually_natAbs_valMinAbs (k i)] with n hn
  simpa only [hn] using gridPrecisionCoefficient_exp_decay n j μ ν k i

open Mettapedia.Analysis.ExponentialLattice
lemma precisionCoefficient_length_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) :
    ‖precisionCoefficient j μ ν k‖≤(2*10^10)*
      Real.exp (-(precisionDecayRate/4)*(length k:ℝ)) :=
  coordinate_decay_to_length (by norm_num : 0<4) (precisionCoefficient j μ ν)
    (by positivity) precisionDecayRate_pos.le (precisionCoefficient_exp_decay j μ ν) k

lemma summable_precisionCoefficient_norm (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k=>‖precisionCoefficient j μ ν k‖) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (precisionCoefficient_length_decay j μ ν)
    ((summable_length_kernel (by linarith [precisionDecayRate_pos] : 0<precisionDecayRate/4) 4).mul_left _)

lemma summable_realPrecision_abs (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k=>|(precisionCoefficient j μ ν k).re|) :=
  Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun _=>Complex.abs_re_le_norm _)
    (summable_precisionCoefficient_norm j μ ν)


open scoped Quaternion
open SU2WilsonBlockPilot SU2WilsonAveragedCartanJets WilsonBlockGauge WilsonKineticWindingOperators
open SU2WilsonAveragedHaarFrames

/-- The actual complete alias prior, lifted covariantly, is the restricted fine
precision filter at the reference lift. No flatness hypothesis or winding truncation is used. -/
theorem priorFilter_eq_restricted_fine {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (f : RootIndex n→ℍ[ℝ]) :
    rootFilter U (fun e q k=>(priorCoefficient j e q k).re) f=
      (fun i=>linkFilter (referenceLift U) (fun μ ν k=>(precisionCoefficient j μ ν k).re)
        (extendFree n f) (freeEdge n i)) := by
  rw [linkFilter_reference_restrict U _ (summable_realPrecision_abs j)]
  simp only [priorCoefficient_fine]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalPrior

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceSoftBlock
open Finset Matrix
open scoped Classical Quaternion
open StrongCouplingCrossing WilsonMaxwellBlock MaxwellAveragedBlock WilsonDyadicGeometry
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedRooted
open WilsonConditionalSymbol WilsonReferenceIntegerPaths WilsonReferenceTangentLift
open WilsonBlockGauge SU2WilsonBlockPilot WilsonFlatKineticComparison SU2WilsonAveragedGaugeCoordinates

lemma freeProfile_single (e : FreeCell) (δ : Cell.Corner) (μ : Fin 4) :
    freeProfile (Pi.single e (1:ℂ)) δ μ=if (δ,μ)=e.val then 1 else 0 := by
  by_cases ht : IsCellTree (δ,μ)
  · have hn : (δ,μ)≠e.val := by intro h;exact e.property (h ▸ ht)
    rw [freeProfile_tree _ _ _ ht,ite_eq_right hn]
  · simp only [freeProfile,dite_eq_right ht,Pi.single_apply,Subtype.ext_iff]

lemma flip_eq_iff (δ ε : Cell.Corner) (μ : Fin 4) :
    SU2WilsonAveragedFourier.flip δ μ=ε ↔ δ=SU2WilsonAveragedFourier.flip ε μ := by
  constructor
  · intro h
    rw [←h,SU2WilsonAveragedGaugeCoordinates.flip_flip]
  · intro h
    rw [h,SU2WilsonAveragedGaugeCoordinates.flip_flip]

lemma blockSymbol_entry (p : Fin 4→ℝ) (μ : Fin 4) (e : FreeCell) :
    blockSymbol p μ e=if e.val.2=μ then
      (1/16:ℂ)*(1+coarseSeam p (SU2WilsonAveragedFourier.flip e.val.1 μ) μ) else 0 := by
  change blockSymbolL p (Pi.single e 1) μ=_
  simp only [blockSymbolL,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.add_apply,profileL_apply,smul_eq_mul,freeProfile_single]
  simp only [Prod.ext_iff,flip_eq_iff]
  by_cases hm : e.val.2=μ
  · subst μ
    simp only [and_true,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp [hm,Ne.symm hm]

lemma cellPoint_add_step {n : ℕ} (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    cellPoint x ε+step μ=
      cellPoint (x+if ε μ=1 then step μ else 0) (SU2WilsonAveragedFourier.flip ε μ) := by
  have h : cellPoint (lowerSite (cellPoint x ε+step μ)) (parity (cellPoint x ε+step μ))=cellPoint x ε+step μ := by
    rw [cellPoint_eq_embed,embed_lowerSite_parity]
  simpa only [lowerSite_add_step,lowerSite_cellPoint,parity_cellPoint,parity_add_step] using h.symm

lemma canonicalBlock_reference_cell {n : ℕ} (U : Link 4 n→SU2)
    (F : Link 4 (doubleIndex n)→ℍ[ℝ]) (x : Site 4 n) (μ : Fin 4) :
    canonicalBlock (referenceLift U) F (x,μ)=
      (1/16:ℝ) • ∑ε : Cell.Corner,(F (cellPoint x ε,μ)+
        if ε μ=1 then F (cellPoint x ε,μ)
        else adjointAction (U (x,μ)) (F (cellPoint (x+step μ) ε,μ))) := by
  simp only [canonicalBlock,connector_reference,adjointAction_one,Finset.sum_add_distrib]
  congr 1
  congr 1
  rw [←Equiv.sum_comp (flipEquiv μ)]
  apply sum_congr rfl
  intro ε _
  simp only [flipEquiv,Equiv.coe_fn_mk,cellPoint_add_step,SU2WilsonAveragedGaugeCoordinates.flip_flip,referenceLift,
    parity_cellPoint,lowerSite_cellPoint]
  simp only [SU2WilsonAveragedFourier.flip,Function.update_self]
  generalize he : ε μ=e
  fin_cases e <;> simp [adjointAction_one]


/-- The two real coefficients in one row of the physical averaged derivative. -/
def localCoefficient (μ : Fin 4) (e : FreeCell) : ℝ :=
  if e.val.2=μ then if e.val.1 μ=1 then 1/8 else 1/16 else 0

def shiftCoefficient (μ : Fin 4) (e : FreeCell) : ℝ :=
  if e.val.2=μ ∧ e.val.1 μ=0 then 1/16 else 0

lemma blockSymbol_two_coefficients (p : Fin 4→ℝ) (μ : Fin 4) (e : FreeCell) :
    blockSymbol p μ e=(localCoefficient μ e:ℂ)+
      (shiftCoefficient μ e:ℂ)*(Circle.exp (p μ):ℂ) := by
  rw [blockSymbol_entry]
  by_cases hm : e.val.2=μ
  · simp only [hm,ite_true,localCoefficient,shiftCoefficient,true_and]
    simp only [coarseSeam,SU2WilsonAveragedFourier.flip,Function.update_self]
    generalize he : e.val.1 μ=δ
    fin_cases δ <;> norm_num [mul_add]
  · simp [hm,localCoefficient,shiftCoefficient]

open WilsonCovariantEnergy WilsonKineticWindingOperators SU2WilsonAveragedCartanJets
open SU2WilsonAveragedHaarFrames

def softBlock {n : ℕ} (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ]) :
    ChannelField (Fin 4) n := fun μ=>∑e,
      (localCoefficient μ e • rootChannelEquiv n f e+
      shiftCoefficient μ e • forward U μ (rootChannelEquiv n f e))

lemma sum_cell_free {W : Type*} [AddCommMonoid W] (g : Cell.Corner×Fin 4→W)
    (hg : ∀q,IsCellTree q → g q=0) : (∑q,g q)=∑q : FreeCell,g q.val := by
  rw [←Fintype.sum_subtype_add_sum_subtype IsCellTree]
  have hz : (∑q : {q : Cell.Corner×Fin 4 // IsCellTree q},g q.val)=0 :=
    Finset.sum_eq_zero (fun q _=>hg q.val q.property)
  rw [hz,zero_add]

lemma extendFree_cell_free {n : ℕ} (f : RootIndex n→ℍ[ℝ]) (e : FreeCell) (x : Site 4 n) :
    extendFree n f (cellPoint x e.val.1,e.val.2)=rootChannelEquiv n f e x := by
  rw [←freeEdge_rootCell,extendFree_freeEdge,rootChannelEquiv_apply]

lemma canonicalBlock_reference_free {n : ℕ} (U : Link 4 n→SU2)
    (f : RootIndex n→ℍ[ℝ]) (x : Site 4 n) (μ : Fin 4) :
    canonicalBlock (referenceLift U) (extendFree n f) (x,μ)=softBlock U f μ x := by
  rw [canonicalBlock_reference_cell,Finset.smul_sum]
  let g (q : Cell.Corner×Fin 4) : ℍ[ℝ] :=
    if q.2=μ then (1/16:ℝ) • (extendFree n f (cellPoint x q.1,q.2)+
      if q.1 μ=1 then extendFree n f (cellPoint x q.1,q.2)
      else adjointAction (U (x,μ)) (extendFree n f (cellPoint (x+step μ) q.1,q.2))) else 0
  have hs : (∑q,g q)=∑ε : Cell.Corner,(1/16:ℝ) •
      (extendFree n f (cellPoint x ε,μ)+if ε μ=1 then extendFree n f (cellPoint x ε,μ)
       else adjointAction (U (x,μ)) (extendFree n f (cellPoint (x+step μ) ε,μ))) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro ε _
    simp only [g,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [←hs,sum_cell_free g]
  · simp only [softBlock,Fintype.sum_apply,Pi.add_apply,Pi.smul_apply]
    apply sum_congr rfl
    intro e _
    simp only [g,extendFree_cell_free,forward,adjointAction]
    by_cases hm : e.val.2=μ
    · simp only [hm,ite_true,localCoefficient,shiftCoefficient,true_and]
      generalize he : e.val.1 μ=δ
      fin_cases δ
      all_goals norm_num
      all_goals module
    · simp [hm,localCoefficient,shiftCoefficient]
  · intro q hq
    have hz (y : Site 4 n) : extendFree n f (cellPoint y q.1,q.2)=0 := by
      apply extendFree_tree
      simpa only [IsTree,IsCellTree,parity_cellPoint] using hq
    simp [g,hz,adjointAction]


lemma rootBlockL_softBlock (n : ℕ) (U : Link 4 n→SU2) (a : SU2WilsonAveragedRooted.Tangent n)
    (x : Site 4 n) (μ : Fin 4) :
    WilsonFlatKineticElimination.rootBlockL n U a (x,μ)=
      softBlock U (fun i=>SU2WilsonCoordinates.imaginary (a i)) μ x := by
  rw [WilsonFlatKineticBounds.rootBlockL_eq_canonicalBlock]
  exact canonicalBlock_reference_free U (fun i=>SU2WilsonCoordinates.imaginary (a i)) x μ

def gramZero (μ : Fin 4) (e f : FreeCell) : ℝ :=
  localCoefficient μ e*localCoefficient μ f+shiftCoefficient μ e*shiftCoefficient μ f

def gramPlus (μ : Fin 4) (e f : FreeCell) : ℝ := localCoefficient μ e*shiftCoefficient μ f

def gramMinus (μ : Fin 4) (e f : FreeCell) : ℝ := shiftCoefficient μ e*localCoefficient μ f

lemma softSymbol_entry (p : Fin 4→ℝ) (e f : FreeCell) :
    ((blockSymbol p).conjTranspose*blockSymbol p) e f=
      ∑μ : Fin 4,((gramZero μ e f:ℂ)+(gramPlus μ e f:ℂ)*(Circle.exp (p μ):ℂ)+
        (gramMinus μ e f:ℂ)*star (Circle.exp (p μ):ℂ)) := by
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro μ _
  rw [Matrix.conjTranspose_apply,blockSymbol_two_coefficients,blockSymbol_two_coefficients]
  have hz : star (Circle.exp (p μ):ℂ)*(Circle.exp (p μ):ℂ)=1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    norm_num
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,gramZero,gramPlus,gramMinus]
  push_cast
  simp only [Circle.coe_exp,Complex.star_def] at hz ⊢
  linear_combination (shiftCoefficient μ e:ℂ)*(shiftCoefficient μ f:ℂ)*hz

open UnitAddTorus Mettapedia.Analysis.PeriodicFourierLocalization
open Mettapedia.Analysis.UnitTorusContinuousFourier WilsonConditionalInverse WilsonConditionalPrior

def softPolynomial (e f : FreeCell) : C(UnitAddTorus (Fin 4),ℂ) :=
  ∑μ : Fin 4,((gramZero μ e f:ℂ) • mFourier 0+
    (gramPlus μ e f:ℂ) • mFourier (Pi.single μ 1)+
    (gramMinus μ e f:ℂ) • mFourier (-Pi.single μ 1))

lemma mFourier_single_angular (p : Fin 4→ℝ) (μ : Fin 4) :
    mFourier (Pi.single μ 1) (torusQuotient p)=(Circle.exp (2*Real.pi*p μ):ℂ) := by
  rw [mFourier_single]
  simp only [torusQuotient,fourier_coe_apply,Int.cast_one,Circle.coe_exp,mul_one]
  congr 1
  push_cast
  ring

lemma softPolynomial_angular (e f : FreeCell) (p : Fin 4→ℝ) :
    softPolynomial e f (torusQuotient p)=
      ((blockSymbol (fun i=>2*Real.pi*p i)).conjTranspose*blockSymbol (fun i=>2*Real.pi*p i)) e f := by
  rw [softSymbol_entry]
  simp only [softPolynomial,ContinuousMap.sum_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,mFourier_zero,ContinuousMap.one_apply,mul_one,
    mFourier_neg,mFourier_single_angular]
  rfl

lemma torusSymbol_split (j : ℕ) (e f : FreeCell) :
    torusSymbol j e f=torusPrior j e f+(4:ℂ) • softPolynomial e f := by
  ext x
  obtain ⟨p,rfl⟩:=isOpenQuotientMap_torusQuotient.surjective x
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,torusSymbol,torusPrior,
    torusDescend_coe,softPolynomial_angular,conditionalSymbol,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  norm_num

def softCoefficient (e f : FreeCell) (k : Fin 4→ℤ) : ℝ :=
  ∑μ : Fin 4,((if k=0 then gramZero μ e f else 0)+
    (if k=Pi.single μ 1 then gramPlus μ e f else 0)+
    (if k= -Pi.single μ 1 then gramMinus μ e f else 0))

lemma softPolynomial_coefficient (e f : FreeCell) (k : Fin 4→ℤ) :
    mFourierCoeff (softPolynomial e f) k=(softCoefficient e f k:ℂ) := by
  change coefficientCLM k (softPolynomial e f)=_
  simp only [softPolynomial,map_sum,map_add,map_smul,coefficientCLM_apply]
  simp only [Mettapedia.Analysis.UnitTorusFourierEnergy.mFourierCoeff_character,softCoefficient,
    Complex.ofReal_sum,Complex.ofReal_add,apply_ite,Complex.ofReal_zero]
  apply sum_congr rfl
  intro μ _
  simp only [smul_eq_mul,mul_one,mul_zero]

lemma symbolCoefficient_split (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    symbolCoefficient j e f k=priorCoefficient j e f k+4*(softCoefficient e f k:ℂ) := by
  change coefficientCLM k (torusSymbol j e f)=_
  rw [torusSymbol_split,map_add,map_smul]
  simp only [coefficientCLM_apply,softPolynomial_coefficient,smul_eq_mul,priorCoefficient]


open WilsonCovariantCommutator WilsonCovariantFourierProduct

lemma integerFilter_coefficient_add {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun k=>a k+b k) f=integerFilter U a f+integerFilter U b f := by
  simp only [integerFilter,add_smul]
  exact (summable_word_series U a ha coordinateWord f).tsum_add
    (summable_word_series U b hb coordinateWord f)

lemma summable_ite_abs (k : Fin 4→ℤ) (c : ℝ) :
    Summable (fun r=>|if r=k then c else 0|) := by
  simpa only [apply_ite,abs_zero] using (hasSum_ite_eq k |c|).summable

lemma integerFilter_ite {n : ℕ} (U : Link 4 n→SU2) (k : Fin 4→ℤ) (c : ℝ)
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun r=>if r=k then c else 0) f=c • word U (coordinateWord k) f := by
  simp only [integerFilter,ite_smul,zero_smul,tsum_ite_eq]

lemma coordinateWord_single_forward {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    word U (coordinateWord (Pi.single μ 1)) f=forward U μ f := by
  fin_cases μ <;> simp [coordinateWord,coordinateWords,axisWord,word,shift]

lemma coordinateWord_single_backward {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    word U (coordinateWord (-Pi.single μ 1)) f=backward U μ f := by
  fin_cases μ <;> simp [coordinateWord,coordinateWords,axisWord,word,shift]

lemma summable_softTerm_abs (μ : Fin 4) (e f : FreeCell) :
    Summable (fun k : Fin 4→ℤ=>|(if k=0 then gramZero μ e f else 0)+
      (if k=Pi.single μ 1 then gramPlus μ e f else 0)+
      (if k= -Pi.single μ 1 then gramMinus μ e f else 0)|) := by
  simpa only [Real.norm_eq_abs] using (((hasSum_ite_eq (0 : Fin 4→ℤ) (gramZero μ e f)).summable.add
    (hasSum_ite_eq (Pi.single μ 1) (gramPlus μ e f)).summable).add
    (hasSum_ite_eq (-Pi.single μ 1) (gramMinus μ e f)).summable).norm

lemma summable_softCoefficient_abs (e f : FreeCell) :
    Summable (fun k=>|softCoefficient e f k|) := by
  have h : Summable (softCoefficient e f) := by
    unfold softCoefficient
    apply summable_sum
    intro μ _
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using summable_softTerm_abs μ e f
  simpa only [Real.norm_eq_abs] using h.norm

lemma integerFilter_softCoefficient {n : ℕ} (U : Link 4 n→SU2) (e f : FreeCell)
    (g : WilsonCovariantEnergy.Field n) :
    integerFilter U (softCoefficient e f) g=
      ∑μ : Fin 4,(gramZero μ e f • g+gramPlus μ e f • forward U μ g+
        gramMinus μ e f • backward U μ g) := by
  change integerFilter U (fun k=>∑μ : Fin 4,((if k=0 then gramZero μ e f else 0)+
    (if k=Pi.single μ 1 then gramPlus μ e f else 0)+
    (if k= -Pi.single μ 1 then gramMinus μ e f else 0))) g=_
  rw [integerFilter_coefficient_sum U univ _ (fun μ _=>summable_softTerm_abs μ e f)]
  apply sum_congr rfl
  intro μ _
  have hab : Summable (fun k : Fin 4→ℤ=>|(if k=0 then gramZero μ e f else 0)+
      (if k=Pi.single μ 1 then gramPlus μ e f else 0)|) := by
    simpa only [Real.norm_eq_abs] using ((hasSum_ite_eq (0 : Fin 4→ℤ) (gramZero μ e f)).summable.add
      (hasSum_ite_eq (Pi.single μ 1) (gramPlus μ e f)).summable).norm
  rw [integerFilter_coefficient_add U _ _ hab (summable_ite_abs _ _),
    integerFilter_coefficient_add U _ _ (summable_ite_abs _ _) (summable_ite_abs _ _)]
  simp only [integerFilter_ite]
  rw [coordinateWord_single_forward,coordinateWord_single_backward]
  rfl


def backwardL {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4) :
    WilsonCovariantEnergy.Field n →ₗ[ℝ] WilsonCovariantEnergy.Field n :=
  (wordMap U [(μ,false)]).toLinearMap

lemma backwardL_apply {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : backwardL U μ f=backward U μ f := rfl

def softAdjoint {n : ℕ} (U : Link 4 n→SU2) (g : ChannelField (Fin 4) n) :
    ChannelField FreeCell n := fun e=>∑μ,
      (localCoefficient μ e • g μ+shiftCoefficient μ e • backwardL U μ (g μ))

lemma softBlock_adjoint {n : ℕ} (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ])
    (g : ChannelField (Fin 4) n) :
    (∑μ,pairing (softBlock U f μ) (g μ))=
      ∑e,pairing (rootChannelEquiv n f e) (softAdjoint U g e) := by
  simp only [softBlock,softAdjoint,pairing_sum_left,pairing_sum_right,
    pairing_add_left,pairing_add_right,pairing_smul_left,pairing_smul_right,
    pairing_forward,backwardL_apply]
  exact sum_comm

/-- The same-axis backward/forward cancellation identifies the full soft Gram
exactly at arbitrary retained backgrounds. -/
theorem softBlock_gram {n : ℕ} (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ]) :
    softAdjoint U (softBlock U f)=matrixFilter U softCoefficient (rootChannelEquiv n f) := by
  funext e
  simp only [softAdjoint,matrixFilter,integerFilter_softCoefficient]
  rw [Finset.sum_comm]
  simp only [softBlock,map_sum,map_add,map_smul,backwardL_apply,backward_forward,
    Finset.smul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro μ _
  apply sum_congr rfl
  intro q _
  simp only [gramZero,gramPlus,gramMinus,smul_add,smul_smul,add_smul]
  module

lemma softBlock_energy {n : ℕ} (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ]) :
    (∑μ,WilsonCovariantEnergy.energy (softBlock U f μ))=
      ∑e,pairing (rootChannelEquiv n f e) (rootChannelEquiv n (rootFilter U softCoefficient f) e) := by
  simp only [←pairing_self]
  rw [softBlock_adjoint,softBlock_gram]
  simp only [rootFilter,LinearEquiv.apply_symm_apply]

lemma canonicalBlock_reference_energy {n : ℕ} (U : Link 4 n→SU2)
    (f : RootIndex n→ℍ[ℝ]) :
    countingMass (canonicalBlock (referenceLift U) (extendFree n f))=
      ∑e,pairing (rootChannelEquiv n f e) (rootChannelEquiv n (rootFilter U softCoefficient f) e) := by
  rw [←softBlock_energy]
  simp only [countingMass,Fintype.sum_prod_type,canonicalBlock_reference_free,WilsonCovariantEnergy.energy]
  exact sum_comm


lemma summable_realPrior_abs (j : ℕ) (e f : FreeCell) :
    Summable (fun k=>|(priorCoefficient j e f k).re|) := by
  simp only [priorCoefficient_fine]
  exact summable_cellDisplacement _ (summable_realPrecision_abs j e.val.2 f.val.2) e.val.1 f.val.1

lemma rootFilter_coefficient_add {n : ℕ} (U : Link 4 n→SU2)
    (a b : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀e f,Summable (fun k=>|a e f k|)) (hb : ∀e f,Summable (fun k=>|b e f k|))
    (f : RootIndex n→ℍ[ℝ]) :
    rootFilter U (fun e q k=>a e q k+b e q k) f=rootFilter U a f+rootFilter U b f := by
  apply (rootChannelEquiv n).injective
  simp only [rootFilter,map_add,LinearEquiv.apply_symm_apply]
  funext e
  simp only [Pi.add_apply,matrixFilter,integerFilter_coefficient_add U _ _ (ha _ _) (hb _ _),Finset.sum_add_distrib]

lemma rootFilter_coefficient_mul {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ) (c : ℝ) (f : RootIndex n→ℍ[ℝ]) :
    rootFilter U (fun e q k=>c*a e q k) f=c • rootFilter U a f := by
  apply (rootChannelEquiv n).injective
  simp only [rootFilter,map_smul,LinearEquiv.apply_symm_apply]
  funext e
  simp only [matrixFilter,integerFilter,mul_smul,tsum_const_smul'',←Finset.smul_sum,Pi.smul_apply]

lemma realSymbolCoefficient_split (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    realSymbolCoefficient j e f k=(priorCoefficient j e f k).re+4*softCoefficient e f k := by
  rw [realSymbolCoefficient,symbolCoefficient_split]
  simp

/-- The full forward conditional filter consists of the restricted complete fine
precision plus four times the exact physical averaging Gram. -/
theorem conditionalFilter_split {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (f : RootIndex n→ℍ[ℝ]) :
    rootFilter U (realSymbolCoefficient j) f=
      (fun i=>linkFilter (referenceLift U) (fun μ ν k=>(precisionCoefficient j μ ν k).re)
        (extendFree n f) (freeEdge n i))+
      (4:ℝ) • (rootChannelEquiv n).symm (softAdjoint U (softBlock U f)) := by
  have he : realSymbolCoefficient j=(fun e q k=>(priorCoefficient j e q k).re+4*softCoefficient e q k) :=
    funext (fun e=>funext (fun q=>funext (realSymbolCoefficient_split j e q)))
  rw [he,rootFilter_coefficient_add U _ _ (summable_realPrior_abs j)
    (fun e q=>by simpa only [abs_mul,show |(4:ℝ)|=4 by norm_num] using
      (summable_softCoefficient_abs e q).mul_left 4),rootFilter_coefficient_mul,
    priorFilter_eq_restricted_fine,softBlock_gram]
  rfl

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceSoftBlock
