import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCellCertificate
import Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalKinetic
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Coercivity of the Wilson reserve and full cell average

The exact cell certificate gives `mass/10 <= curl^2 + 64 average^2`
for four arbitrary orthogonal neighbour transports. Hence the positive
Wilson reserve `1/557568`, together with any kernel width ratio at least
four, retains the existing rate `uniformConditionalRate 4`.

The rooted chart preserves the counting mass exactly. The Wilson Hessian
at its reference is bounded below by the covariant curl form minus
`312 * theta * mass` when every retained plaquette chord is at most theta.
The full kernel dictionary, uniform control on a chart, the complete
generated kinetic tensor and spatially weighted estimates remain separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalCoercivity
open WilsonConditionalCellCertificate
open Mettapedia.Analysis.IsometricGramCertificate

section Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def coefficientRows (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (r : Fin 100) : E :=
  ∑ a : Option (Fin 4) × Fin 49,
    cellCoefficient r (flatten a) • Mettapedia.Analysis.IsometricGramCertificate.transported U v a

private def coefficientCurl (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (r : Fin 96) : E :=
  coefficientRows U v (r.castAdd 4)

private def coefficientAverage (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (μ : Fin 4) : E :=
  (1/8:ℝ) • coefficientRows U v (μ.natAdd 96)

def edgeValue (v : Fin 49 → E) (edge : Nat) : E :=
  ∑ i,if freeEdge i.val=edge then v i else 0

private def deltaRow (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (m edge : Nat) : E :=
  ∑ a : Option (Fin 4) × Fin 49,
    (if (flatten a).val/49=m ∧ freeEdge ((flatten a).val%49)=edge then (1:ℝ) else 0) •
      transported U v a

private theorem deltaRow_zero (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (edge : Nat) :
    deltaRow U v 0 edge=edgeValue v edge := by
  simp [deltaRow,Fintype.sum_prod_type,Fintype.sum_option,flatten_div,flatten_mod,
    transported,edgeValue]

private theorem deltaRow_succ (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (ν : Fin 4) (edge : Nat) :
    deltaRow U v (ν.val+1) edge=U ν (edgeValue v edge) := by
  simp only [deltaRow,Fintype.sum_prod_type,Fintype.sum_option,flatten_div,flatten_mod,
    transported,edgeValue,Nat.zero_ne_add_one,false_and,ite_false,zero_smul,
    Finset.sum_const_zero,zero_add,Nat.add_right_cancel_iff,Fin.val_inj]
  simp only [ite_and,ite_smul,one_smul,zero_smul,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

private def indicator (a : Option (Fin 4) × Fin 49) (m edge : Nat) : ℝ :=
  if (flatten a).val/49=m ∧ freeEdge ((flatten a).val%49)=edge then 1 else 0

private theorem curl_coefficient (r : Fin 96) (a : Option (Fin 4) × Fin 49) :
    cellCoefficient (r.castAdd 4) (flatten a)=
      indicator a 0 (4*(r.val%16)+(plane (r.val/16)).1)-
      indicator a (if cellBit (r.val%16) (plane (r.val/16)).2=0 then 0 else (plane (r.val/16)).2+1)
        (4*flipCell (r.val%16) (plane (r.val/16)).2+(plane (r.val/16)).1)+
      indicator a (if cellBit (r.val%16) (plane (r.val/16)).1=0 then 0 else (plane (r.val/16)).1+1)
        (4*flipCell (r.val%16) (plane (r.val/16)).1+(plane (r.val/16)).2)-
      indicator a 0 (4*(r.val%16)+(plane (r.val/16)).2) := by
  simp only [cellCoefficient,scaledCellCoefficient,Fin.val_castAdd,r.isLt,ite_true,
    Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,indicator]
  split_ifs <;> norm_num

private theorem coefficientCurl_delta (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (r : Fin 96) :
    coefficientCurl U v r=
      deltaRow U v 0 (4*(r.val%16)+(plane (r.val/16)).1)-
      deltaRow U v (if cellBit (r.val%16) (plane (r.val/16)).2=0 then 0 else (plane (r.val/16)).2+1)
        (4*flipCell (r.val%16) (plane (r.val/16)).2+(plane (r.val/16)).1)+
      deltaRow U v (if cellBit (r.val%16) (plane (r.val/16)).1=0 then 0 else (plane (r.val/16)).1+1)
        (4*flipCell (r.val%16) (plane (r.val/16)).1+(plane (r.val/16)).2)-
      deltaRow U v 0 (4*(r.val%16)+(plane (r.val/16)).2) := by
  simp only [coefficientCurl,coefficientRows,curl_coefficient,sub_smul,add_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,deltaRow,indicator]

private lemma plane_bounds (p : Fin 6) : (plane p.val).1<4 ∧ (plane p.val).2<4 := by
  fin_cases p <;> decide +kernel

/-- Covariant cell curl, with a neighbour transport at a wrapped face. -/
def cellCurl (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (r : Fin 96) : E :=
  let p : Fin 6 := ⟨r.val/16,by omega⟩
  let μ : Fin 4 := ⟨(plane p.val).1,(plane_bounds p).1⟩
  let ν : Fin 4 := ⟨(plane p.val).2,(plane_bounds p).2⟩
  edgeValue v (4*(r.val%16)+μ.val)-
    (if cellBit (r.val%16) ν.val=0 then edgeValue v (4*flipCell (r.val%16) ν.val+μ.val)
      else U ν (edgeValue v (4*flipCell (r.val%16) ν.val+μ.val)))+
    (if cellBit (r.val%16) μ.val=0 then edgeValue v (4*flipCell (r.val%16) μ.val+ν.val)
      else U μ (edgeValue v (4*flipCell (r.val%16) μ.val+ν.val)))-
    edgeValue v (4*(r.val%16)+ν.val)

private theorem coefficientCurl_eq_cellCurl (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (r : Fin 96) :
    coefficientCurl U v r=cellCurl U v r := by
  rw [coefficientCurl_delta]
  unfold cellCurl
  simp only [deltaRow_zero]
  have hp := plane_bounds (⟨r.val/16,by omega⟩ : Fin 6)
  have hm := deltaRow_succ U v (⟨(plane (r.val/16)).1,hp.1⟩ : Fin 4)
    (4*flipCell (r.val%16) (plane (r.val/16)).1+(plane (r.val/16)).2)
  have hn := deltaRow_succ U v (⟨(plane (r.val/16)).2,hp.2⟩ : Fin 4)
    (4*flipCell (r.val%16) (plane (r.val/16)).2+(plane (r.val/16)).1)
  split_ifs <;> simp only [deltaRow_zero,hm,hn]


/-- Full path average regrouped over the independent fine edges. -/
def cellAverage (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (μ : Fin 4) : E :=
  (1/16:ℝ) • ∑ i : Fin 49,
    if freeEdge i.val%4=μ.val then
      if cellBit (freeEdge i.val/4) μ.val=0 then v i+U μ (v i) else (2:ℝ) • v i
    else 0

private lemma average_none_coefficient (μ : Fin 4) (i : Fin 49) :
    cellCoefficient (μ.natAdd 96) (flatten (none,i))=
      if freeEdge i.val%4=μ.val then
        if cellBit (freeEdge i.val/4) μ.val=0 then (1:ℝ)/2 else 1 else 0 := by
  have hr : ¬96+μ.val<96 := by omega
  simp only [cellCoefficient,scaledCellCoefficient,Fin.val_natAdd,hr,ite_false,
    Nat.add_sub_cancel_left,flatten_div,flatten_mod,ite_true,Int.cast_ite,
    Int.cast_ofNat,Int.cast_zero]
  split_ifs <;> norm_num

private lemma average_some_coefficient (μ ν : Fin 4) (i : Fin 49) :
    cellCoefficient (μ.natAdd 96) (flatten (some ν,i))=
      if ν=μ then
        if freeEdge i.val%4=μ.val ∧ cellBit (freeEdge i.val/4) μ.val=0 then (1:ℝ)/2 else 0
      else 0 := by
  have hr : ¬96+μ.val<96 := by omega
  simp only [cellCoefficient,scaledCellCoefficient,Fin.val_natAdd,hr,ite_false,
    Nat.add_sub_cancel_left,flatten_div,flatten_mod,Nat.succ_ne_zero,
    Nat.add_right_cancel_iff,Fin.val_inj,Int.cast_ite,Int.cast_ofNat,Int.cast_zero]
  split_ifs <;> simp_all <;> norm_num

private theorem coefficientAverage_eq_cellAverage (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) (μ : Fin 4) :
    coefficientAverage U v μ=cellAverage U v μ := by
  simp only [coefficientAverage,coefficientRows,Fintype.sum_prod_type,Fintype.sum_option,
    transported,average_none_coefficient,average_some_coefficient,
    ite_smul,zero_smul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold cellAverage
  rw [smul_add,Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all <;> module


private theorem coefficient_coercivity (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) :
    (1/10:ℝ)*(∑ i,‖v i‖^2)≤
      (∑ r,‖coefficientCurl U v r‖^2)+64*∑ μ,‖coefficientAverage U v μ‖^2 := by
  have h := coefficient_isometry_gap U v
  change (1/10:ℝ)*(∑ i,‖v i‖^2)≤∑ r,‖coefficientRows U v r‖^2 at h
  rw [Fin.sum_univ_add (a := 96) (b := 4)] at h
  have ha (μ : Fin 4) : 64*‖coefficientAverage U v μ‖^2=‖coefficientRows U v (μ.natAdd 96)‖^2 := by
    simp only [coefficientAverage,norm_smul,Real.norm_eq_abs]
    norm_num
    ring
  simpa only [coefficientCurl,Finset.mul_sum,ha] using h

/-- Uniform coercivity for the geometric cell curl and full path average. -/
theorem cell_coercivity (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) :
    (1/10:ℝ)*(∑ i,‖v i‖^2)≤
      (∑ r,‖cellCurl U v r‖^2)+64*∑ μ,‖cellAverage U v μ‖^2 := by
  simpa only [coefficientCurl_eq_cellCurl,coefficientAverage_eq_cellAverage]
    using coefficient_coercivity U v

open Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness

theorem uniformConditionalRate_le_retained_reserve : uniformConditionalRate 4 ≤ (63/64:ℝ)*(wilsonReserve/10) := by
  rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  have hπ : (31/10:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d2]
  have hπ2 : (31/10:ℝ)^2 ≤ Real.pi^2 :=
    (sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr hπ
  apply (div_le_iff₀ (by positivity [Real.pi_pos] :
    0 < ((4:ℝ)+32)*(65536+32/4)*Real.pi^2)).mpr
  unfold wilsonReserve
  nlinarith only [hπ2]

theorem uniformConditionalRate_le_reserve_tenth : uniformConditionalRate 4 ≤ wilsonReserve/10 := by
  apply uniformConditionalRate_le_retained_reserve.trans
  exact mul_le_of_le_one_left (by positivity [wilsonReserve_pos]) (by norm_num)

theorem conditional_rate_cell_bound {α : ℝ} (hα : 4≤α)
    (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) :
    uniformConditionalRate 4*(∑ i,‖v i‖^2)≤
      wilsonReserve*(∑ r,‖cellCurl U v r‖^2)+α*(∑ μ,‖cellAverage U v μ‖^2) := by
  have hm : 0≤∑ i,‖v i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0≤∑ μ,‖cellAverage U v μ‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h64 : 64*wilsonReserve ≤ α := by
    have hh : (64:ℝ)*wilsonReserve ≤ 4 := by norm_num [wilsonReserve]
    exact hh.trans hα
  calc
    _ ≤ (wilsonReserve/10)*(∑ i,‖v i‖^2) :=
      mul_le_mul_of_nonneg_right uniformConditionalRate_le_reserve_tenth hm
    _ = wilsonReserve*((1/10)*(∑ i,‖v i‖^2)) := by ring
    _ ≤ wilsonReserve*((∑ r,‖cellCurl U v r‖^2)+64*∑ μ,‖cellAverage U v μ‖^2) :=
      mul_le_mul_of_nonneg_left (cell_coercivity U v) wilsonReserve_pos.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h64 hp]


theorem conditional_rate_tilted_cell_bound
    {α t : ℝ} (hα : 4≤α) (ht : t≤1/64)
    (U : Fin 4 → E →ₗᵢ[ℝ] E) (v : Fin 49 → E) :
    uniformConditionalRate 4*(∑ i,‖v i‖^2)≤
      (1-t)*wilsonReserve*(∑ r,‖cellCurl U v r‖^2)+α*(∑ μ,‖cellAverage U v μ‖^2) := by
  have hm : 0≤∑ i,‖v i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0≤∑ r,‖cellCurl U v r‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0≤∑ μ,‖cellAverage U v μ‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hres : (63/64:ℝ)*wilsonReserve≤(1-t)*wilsonReserve := by
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) wilsonReserve_pos.le
  have h64 : 64*((63/64:ℝ)*wilsonReserve)≤α := by
    have hh : (64:ℝ)*((63/64)*wilsonReserve)≤4 := by norm_num [wilsonReserve]
    exact hh.trans hα
  calc
    _ ≤ ((63/64:ℝ)*(wilsonReserve/10))*(∑ i,‖v i‖^2) :=
      mul_le_mul_of_nonneg_right uniformConditionalRate_le_retained_reserve hm
    _ = ((63/64:ℝ)*wilsonReserve)*((1/10)*(∑ i,‖v i‖^2)) := by ring
    _ ≤ ((63/64:ℝ)*wilsonReserve)*
        ((∑ r,‖cellCurl U v r‖^2)+64*∑ μ,‖cellAverage U v μ‖^2) :=
      mul_le_mul_of_nonneg_left (cell_coercivity U v) (by positivity [wilsonReserve_pos])
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hres hc,
      mul_le_mul_of_nonneg_right h64 hp]


end Cell

/-! ## Exact normalization of the actual rooted chart -/

section RootedCoordinates
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedHessian

def rootedExtension {E : Type*} [Zero E] (n : Nat) (a : RootIndex n → E)
    (e : Link 4 (doubleIndex n)) : E :=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl _) => 0
  | .inl (.inr l) => a (.inl l)
  | .inr j => if hj : IsTree j.val then 0 else a (.inr ⟨j,hj⟩)

theorem norm_rootedExtension {E : Type*} [NormedAddCommGroup E]
    (n : Nat) (a : RootIndex n → E) (e : Link 4 (doubleIndex n)) :
    ‖rootedExtension n a e‖=rootedAmplitude n (fun i => ‖a i‖) e := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · simp only [rootedExtension,rootedAmplitude,Equiv.symm_apply_apply,norm_zero]
  · simp only [rootedExtension,rootedAmplitude,Equiv.symm_apply_apply]
  · simp only [rootedExtension,rootedAmplitude,Equiv.symm_apply_apply]
    split_ifs <;> simp only [norm_zero]

theorem rootedExtension_mass {E : Type*} [NormedAddCommGroup E]
    (n : Nat) (a : RootIndex n → E) :
    (∑ e : Link 4 (doubleIndex n),‖rootedExtension n a e‖^2)=∑ i,‖a i‖^2 := by
  simp_rw [norm_rootedExtension]
  exact rootedAmplitude_mass n _

theorem hasDerivAt_rootedChart (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) (e : Link 4 (doubleIndex n)) :
    HasDerivAt (fun t : ℝ => quaternion (rootedChart n V (t • A) e))
      (rootedExtension n (fun i => imaginary (A i)) e*quaternion (referenceLift V e)) 0 := by
  rw [←rootedChart_zero n V]
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  all_goals simp only [rootedExtension,Equiv.symm_apply_apply]
  · simp only [rootedExtension,Equiv.symm_apply_apply,zero_mul,
      rootedChart,rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    exact hasDerivAt_const (0:ℝ) (quaternion (1:SU2))
  · have h := (hasDerivAt_expChart (A (.inl i))).mul_const (quaternion (V i))
    simpa only [rootedExtension,Equiv.symm_apply_apply,
      rootedChart,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul,Pi.smul_apply,Pi.zero_apply,expChart_zero,quaternion_one] using h
  · by_cases hj : IsTree j.val
    · simp only [rootedExtension,Equiv.symm_apply_apply,dite_eq_left hj,zero_mul,
        rootedChart,rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply]
      exact hasDerivAt_const (0:ℝ) (quaternion (1:SU2))
    · have h := (hasDerivAt_expChart (A (.inr ⟨j,hj⟩))).mul_const
        (quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V ⟨j,hj⟩))
      simpa only [rootedExtension,Equiv.symm_apply_apply,dite_eq_right hj,
        rootedChart,rootedSection,blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.one_apply,Pi.mul_apply,
        quaternion_mul,Pi.smul_apply,Pi.zero_apply,expChart_zero,quaternion_one,one_mul] using h

theorem rootedChart_derivative_mass (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) :
    (∑ e : Link 4 (doubleIndex n),‖deriv (fun t : ℝ => quaternion (rootedChart n V (t • A) e)) 0‖^2)=
      SU2HaarLaplace.coordinateMass A := by
  simp_rw [(hasDerivAt_rootedChart n V A _).deriv,norm_mul,norm_quaternion,mul_one]
  rw [rootedExtension_mass]
  simp only [SU2HaarLaplace.coordinateMass,norm_imaginary]


end RootedCoordinates

/-! ## The full Wilson curl term and its curvature contacts -/

section WilsonCurvature
set_option backward.isDefEq.respectTransparency false
open scoped Quaternion
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedLinearization

/-- The adjoint action of a retained SU(2) link on quaternion fluctuations. -/
def adjointQuaternion (q : SU2) : ℍ →ₗᵢ[ℝ] ℍ where
  toFun a := quaternion q*a*star (quaternion q)
  map_add' a b := by simp only [mul_add,add_mul]
  map_smul' r a := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  norm_map' a := by
    change ‖quaternion q*a*star (quaternion q)‖=‖a‖
    simp only [norm_mul,norm_star,norm_quaternion,one_mul,mul_one]

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

private theorem potential_second_eq_gram_contact {f : ℝ → SU2}
    (hf : ContDiff ℝ 2 (fun t => quaternion (f t))) :
    deriv (deriv (fun t => SU2WilsonBlockIntegration.potential (f t))) 0 =
      ‖deriv (fun t => quaternion (f t)) 0‖^2+
        ⟪quaternion (f 0)-1,deriv (deriv (fun t => quaternion (f t))) 0⟫_ℝ := by
  have hu := WilsonConditionalKinetic.unit_accel_inner hf (fun t => norm_quaternion (f t))
  rw [inner_sub_left,inner_one,hu]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  rw [deriv2_oneMinusReal hf]
  ring

private theorem potential_second_gram_lower {f : ℝ → SU2} {a θ : ℝ}
    (hf : UnitCurveJet (fun t => quaternion (f t)) 0 a)
    (hθ : ‖quaternion (f 0)-1‖≤θ) :
    ‖deriv (fun t => quaternion (f t)) 0‖^2-θ*a^2≤
      deriv (deriv (fun t => SU2WilsonBlockIntegration.potential (f t))) 0 := by
  rw [potential_second_eq_gram_contact hf.smooth]
  have hi := abs_real_inner_le_norm (quaternion (f 0)-1)
    (deriv (deriv (fun t => quaternion (f t))) 0)
  have hb : |⟪quaternion (f 0)-1,
      deriv (deriv (fun t => quaternion (f t))) 0⟫_ℝ|≤θ*a^2 :=
    hi.trans (mul_le_mul hθ hf.acceleration (norm_nonneg _) ((norm_nonneg _).trans hθ))
  linarith only [(abs_le.mp hb).1]

private theorem conjugate_mul (q r : SU2) (a : ℍ) :
    adjointQuaternion (q*r) a=adjointQuaternion q (adjointQuaternion r a) := by
  change quaternion (q*r)*a*star (quaternion (q*r))=
    quaternion q*(quaternion r*a*star (quaternion r))*star (quaternion q)
  simp only [quaternion_mul,star_mul,mul_assoc]

private theorem norm_conjugate_sub (q : SU2) (a : ℍ) :
    ‖adjointQuaternion q a-a‖≤2*‖quaternion q-1‖*‖a‖ := by
  have he : adjointQuaternion q a-a=
      (quaternion q-1)*a*star (quaternion q)+a*(star (quaternion q)-1) := by
    change quaternion q*a*star (quaternion q)-a=_
    noncomm_ring
  rw [he]
  have hs : ‖star (quaternion q)-1‖=‖quaternion q-1‖ := by
    calc
      _=‖star (quaternion q-1)‖ := by rw [star_sub,star_one]
      _=‖quaternion q-1‖ := norm_star _
  calc
    _≤‖(quaternion q-1)*a*star (quaternion q)‖+‖a*(star (quaternion q)-1)‖ := norm_add_le _ _
    _=2*‖quaternion q-1‖*‖a‖ := by
      rw [norm_mul,norm_mul,norm_mul,norm_star,norm_quaternion,hs]
      ring

private def orderedTangent (q : Fin 4 → SU2) (a : Fin 4 → ℍ) : ℍ :=
  let H := q 0*q 1*(q 2)⁻¹*(q 3)⁻¹
  a 0+adjointQuaternion (q 0) (a 1)-
    adjointQuaternion (H*q 3) (a 2)-adjointQuaternion H (a 3)

private def referenceCurl (q : Fin 4 → SU2) (a : Fin 4 → ℍ) : ℍ :=
  a 0+adjointQuaternion (q 0) (a 1)-adjointQuaternion (q 3) (a 2)-a 3

private theorem orderedTangent_sub_reference (q : Fin 4 → SU2) (a : Fin 4 → ℍ) :
    orderedTangent q a-referenceCurl q a =
      -(adjointQuaternion (q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)
          (adjointQuaternion (q 3) (a 2)+a 3)-
        (adjointQuaternion (q 3) (a 2)+a 3)) := by
  simp only [orderedTangent,referenceCurl,conjugate_mul,map_add]
  abel

private theorem norm_orderedTangent_sub_reference (q : Fin 4 → SU2) (a : Fin 4 → ℍ) :
    ‖orderedTangent q a-referenceCurl q a‖≤
      2*‖quaternion (q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)-1‖*(‖a 2‖+‖a 3‖) := by
  rw [orderedTangent_sub_reference,norm_neg]
  apply (norm_conjugate_sub _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_add_le _ _).trans_eq (by rw [LinearIsometry.norm_map])

private theorem norm_referenceCurl_le (q : Fin 4 → SU2) (a : Fin 4 → ℍ) :
    ‖referenceCurl q a‖≤∑ i,‖a i‖ := by
  unfold referenceCurl
  calc
    _≤‖a 0+adjointQuaternion (q 0) (a 1)-adjointQuaternion (q 3) (a 2)‖+‖a 3‖ := norm_sub_le _ _
    _≤(‖a 0+adjointQuaternion (q 0) (a 1)‖+‖adjointQuaternion (q 3) (a 2)‖)+‖a 3‖ := by
      linarith only [norm_sub_le (a 0+adjointQuaternion (q 0) (a 1))
        (adjointQuaternion (q 3) (a 2))]
    _≤(‖a 0‖+‖adjointQuaternion (q 0) (a 1)‖+‖adjointQuaternion (q 3) (a 2)‖)+‖a 3‖ := by
      linarith only [norm_add_le (a 0) (adjointQuaternion (q 0) (a 1))]
    _=∑ i,‖a i‖ := by simp only [LinearIsometry.norm_map,Fin.sum_univ_four]

private theorem norm_orderedTangent_le (q : Fin 4 → SU2) (a : Fin 4 → ℍ) :
    ‖orderedTangent q a‖≤∑ i,‖a i‖ := by
  unfold orderedTangent
  calc
    _≤‖a 0+adjointQuaternion (q 0) (a 1)-
      adjointQuaternion ((q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)*q 3) (a 2)‖+
      ‖adjointQuaternion (q 0*q 1*(q 2)⁻¹*(q 3)⁻¹) (a 3)‖ := norm_sub_le _ _
    _≤(‖a 0+adjointQuaternion (q 0) (a 1)‖+
      ‖adjointQuaternion ((q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)*q 3) (a 2)‖)+
      ‖adjointQuaternion (q 0*q 1*(q 2)⁻¹*(q 3)⁻¹) (a 3)‖ := by
      linarith only [norm_sub_le (a 0+adjointQuaternion (q 0) (a 1))
        (adjointQuaternion ((q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)*q 3) (a 2))]
    _≤(‖a 0‖+‖adjointQuaternion (q 0) (a 1)‖+
      ‖adjointQuaternion ((q 0*q 1*(q 2)⁻¹*(q 3)⁻¹)*q 3) (a 2)‖)+
      ‖adjointQuaternion (q 0*q 1*(q 2)⁻¹*(q 3)⁻¹) (a 3)‖ := by
      linarith only [norm_add_le (a 0) (adjointQuaternion (q 0) (a 1))]
    _=∑ i,‖a i‖ := by simp only [LinearIsometry.norm_map,Fin.sum_univ_four]

private theorem normSquare_difference {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖^2-‖y‖^2|≤(‖x‖+‖y‖)*‖x-y‖ := by
  have he : ‖x‖^2-‖y‖^2=(‖x‖+‖y‖)*(‖x‖-‖y‖) := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖+‖y‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)

private theorem orderedTangent_gram_lower (q : Fin 4 → SU2) (a : Fin 4 → ℍ) {θ : ℝ}
    (hθ : ‖quaternion (holonomy q)-1‖≤θ) :
    ‖referenceCurl q a‖^2-4*θ*(∑ i,‖a i‖)^2≤‖orderedTangent q a‖^2 := by
  let r : ℝ := ∑ i,‖a i‖
  have hr : 0≤r := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hθ0 : 0≤θ := (norm_nonneg _).trans hθ
  have h23 : ‖a 2‖+‖a 3‖≤r := by
    dsimp [r]
    rw [Fin.sum_univ_four]
    linarith only [norm_nonneg (a 0),norm_nonneg (a 1)]
  have hd : ‖orderedTangent q a-referenceCurl q a‖≤2*θ*r := by
    apply (norm_orderedTangent_sub_reference q a).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hθ (by norm_num)) h23
      (by positivity) (by positivity)
  have hb : |‖orderedTangent q a‖^2-‖referenceCurl q a‖^2|≤4*θ*r^2 := by
    apply (normSquare_difference _ _).trans
    calc
      _≤(r+r)*(2*θ*r) := mul_le_mul
        (add_le_add (norm_orderedTangent_le q a) (norm_referenceCurl_le q a))
        hd (by positivity) (by positivity)
      _=4*θ*r^2 := by ring
  linarith only [(abs_le.mp hb).1]

private theorem orderedTangent_product (q : Fin 4 → SU2) (a : Fin 4 → ℍ)
    (ha : ∀ i,star (a i)=-a i) :
    orderedTangent q a*quaternion (holonomy q)=
      (((a 0*quaternion (q 0))*quaternion (q 1)+
          quaternion (q 0)*(a 1*quaternion (q 1)))*star (quaternion (q 2))+
        (quaternion (q 0)*quaternion (q 1))*star (a 2*quaternion (q 2)))*star (quaternion (q 3))+
      (quaternion (q 0)*quaternion (q 1)*star (quaternion (q 2)))*star (a 3*quaternion (q 3)) := by
  have hc (r : SU2) : star (quaternion r)*quaternion r=1 := by
    rw [Quaternion.star_mul_self,normSq_quaternion]
    simp
  have hconj (r : SU2) (x : ℍ) : adjointQuaternion r x * quaternion r = quaternion r * x := by
    change quaternion r * x * star (quaternion r) * quaternion r = _
    rw [mul_assoc, hc, mul_one]
  change (a 0 + adjointQuaternion (q 0) (a 1) -
      adjointQuaternion (holonomy q * q 3) (a 2) - adjointQuaternion (holonomy q) (a 3)) *
      quaternion (holonomy q) = _
  have hh : holonomy q * q 3 = q 0 * q 1 * (q 2)⁻¹ := by simp [holonomy]
  rw [hh, sub_mul, sub_mul, add_mul, hconj, holonomy, quaternion_mul, quaternion_inv_star]
  rw [← mul_assoc (adjointQuaternion _ (a 2)), hconj]
  simp only [quaternion_mul, quaternion_inv_star, star_mul, ha]
  rw [← mul_assoc (adjointQuaternion _ (a 1)), ← mul_assoc (adjointQuaternion _ (a 1)),
    ← mul_assoc (adjointQuaternion _ (a 1)), hconj]
  noncomm_ring

private theorem hasDerivAt_holonomy (f : ℝ → Fin 4 → SU2) (a : Fin 4 → ℍ)
    (ha : ∀ i,star (a i)=-a i)
    (hf : ∀ i,HasDerivAt (fun t => quaternion (f t i))
      (a i*quaternion (f 0 i)) 0) :
    HasDerivAt (fun t => quaternion (holonomy (f t)))
      (orderedTangent (f 0) a*quaternion (holonomy (f 0))) 0 := by
  have hs (i : Fin 4) : HasDerivAt (fun t => star (quaternion (f t i)))
      (star (a i*quaternion (f 0 i))) 0 := by
    exact (hf i).star
  have h := (((hf 0).mul (hf 1)).mul (hs 2)).mul (hs 3)
  rw [orderedTangent_product (f 0) a ha]
  convert! h using 1 <;>
    simp only [holonomy,quaternion_mul,quaternion_inv_star,Pi.mul_apply,Function.comp_apply]
  funext t
  rfl

open WilsonDyadicGeometry WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonBlockIntegration

private theorem rootedExtension_imaginary_star (n : Nat) (A : Tangent n)
    (e : Link 4 (doubleIndex n)) :
    star (rootedExtension n (fun i => imaginary (A i)) e)=
      -rootedExtension n (fun i => imaginary (A i)) e := by
  have hs (i : RootIndex n) : star (imaginary (A i))=-imaginary (A i) := by
    apply Quaternion.ext <;> simp [imaginary]
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  all_goals simp only [rootedExtension,Equiv.symm_apply_apply]
  · simp
  · exact hs _
  · split_ifs <;> simp only [hs,star_zero,neg_zero]

private theorem hasDerivAt_rooted_holonomy (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    HasDerivAt (fun t : ℝ => quaternion (holonomy (fun i => rootedChart n V (t • A) (linkAt p i))))
      (orderedTangent (fun i => referenceLift V (linkAt p i))
        (fun i => rootedExtension n (fun j => imaginary (A j)) (linkAt p i))*
          quaternion (holonomy (fun i => referenceLift V (linkAt p i)))) 0 := by
  have h := hasDerivAt_holonomy
    (fun t i => rootedChart n V (t • A) (linkAt p i))
    (fun i => rootedExtension n (fun j => imaginary (A j)) (linkAt p i))
    (fun i => rootedExtension_imaginary_star n A _)
    (fun i => by simpa only [zero_smul,rootedChart_zero] using
      hasDerivAt_rootedChart n V A (linkAt p i))
  simpa only [zero_smul,rootedChart_zero] using h

private theorem rootedAmplitude_three_norm (n : Nat) (A : Tangent n)
    (e : Link 4 (doubleIndex n)) :
    rootedAmplitude n (fun i => 3*‖A i‖) e=
      3*‖rootedExtension n (fun i => imaginary (A i)) e‖ := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  all_goals simp only [rootedAmplitude,rootedExtension,Equiv.symm_apply_apply]
  · simp
  · rw [norm_imaginary]
  · split_ifs <;> simp only [norm_imaginary,norm_zero,mul_zero]

private theorem rootedHolonomy_jet (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    UnitCurveJet (fun t => quaternion (holonomy (fun i => rootedChart n V (t • A) (linkAt p i))))
      0 (3*∑ i : Fin 4,‖rootedExtension n (fun j => imaginary (A j)) (linkAt p i)‖) := by
  have h := (relativeUnitCurveJet_holonomy
    (fun t => rootedChart n V (t • A)) (fun t => rootedChart n V (t • A))
    (rootedAmplitude n (fun i => 3*‖A i‖)) (fun e => WilsonConditionalKinetic.rootedRay_jet n V A e) p).left
  simpa only [rootedAmplitude_three_norm,Finset.mul_sum] using h

private theorem actual_plaquette_second_lower (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) (p : Plaquette 4 (doubleIndex n)) {θ : ℝ}
    (hθ : ‖quaternion (holonomy (fun i => referenceLift V (linkAt p i)))-1‖≤θ) :
    ‖referenceCurl (fun i => referenceLift V (linkAt p i))
      (fun i => rootedExtension n (fun j => imaginary (A j)) (linkAt p i))‖^2-
        13*θ*(∑ i : Fin 4,‖rootedExtension n (fun j => imaginary (A j)) (linkAt p i)‖)^2≤
      deriv (deriv (fun t : ℝ => potential (holonomy (fun i => rootedChart n V (t • A) (linkAt p i))))) 0 := by
  let q : Fin 4 → SU2 := fun i => referenceLift V (linkAt p i)
  let a : Fin 4 → ℍ := fun i => rootedExtension n (fun j => imaginary (A j)) (linkAt p i)
  have hθ' : ‖quaternion (holonomy (fun i => rootedChart n V ((0:ℝ) • A) (linkAt p i)))-1‖≤θ := by
    simpa only [zero_smul,rootedChart_zero] using hθ
  have h1 := potential_second_gram_lower (rootedHolonomy_jet n V A p) hθ'
  have hd : ‖deriv (fun t : ℝ => quaternion (holonomy (fun i => rootedChart n V (t • A) (linkAt p i)))) 0‖^2=
      ‖orderedTangent q a‖^2 := by
    rw [(hasDerivAt_rooted_holonomy n V A p).deriv,norm_mul,norm_quaternion,mul_one]
  rw [hd] at h1
  have h2 := orderedTangent_gram_lower q a hθ
  change ‖referenceCurl q a‖^2-13*θ*(∑ i,‖a i‖)^2≤_
  change ‖orderedTangent q a‖^2-θ*(3*∑ i,‖a i‖)^2≤_ at h1
  nlinarith only [h1,h2]

def covariantCurl (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) : ℍ :=
  referenceCurl (fun i => referenceLift V (linkAt p i))
    (fun i => rootedExtension n (fun j => imaginary (A j)) (linkAt p i))

theorem actual_wilson_hessian_lower (n : Nat) (V : Link 4 n → SU2)
    (A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ) :
    (∑ p,‖covariantCurl n V A p‖^2)-312*θ*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
        (rootedChart n V (t • A)))) 0 := by
  let a : Link 4 (doubleIndex n) → ℍ := rootedExtension n (fun i => imaginary (A i))
  let f (p : Plaquette 4 (doubleIndex n)) (t : ℝ) :=
    SU2WilsonBlockIntegration.potential (holonomy (fun i => rootedChart n V (t • A) (linkAt p i)))
  have hf (p : Plaquette 4 (doubleIndex n)) : ContDiffAt ℝ 2 (f p) 0 :=
    (contDiff_potential _ (rootedHolonomy_jet n V A p).smooth).contDiffAt
  have hp (p : Plaquette 4 (doubleIndex n)) :
      ‖covariantCurl n V A p‖^2-13*θ*(∑ i : Fin 4,‖a (linkAt p i)‖)^2≤
        deriv (deriv (f p)) 0 :=
    actual_plaquette_second_lower n V A p (WilsonConditionalKinetic.fine_reference_chord V hθ hV p)
  have hs := Finset.sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 (doubleIndex n)))) => hp p)
  have hm : (∑ e,‖a e‖^2)=SU2HaarLaplace.coordinateMass A := by
    rw [show (∑ e,‖a e‖^2)=∑ i,‖imaginary (A i)‖^2 from rootedExtension_mass n _]
    simp only [norm_imaginary,SU2HaarLaplace.coordinateMass]
  have ha : (∑ p : Plaquette 4 (doubleIndex n),(∑ i : Fin 4,‖a (linkAt p i)‖)^2)≤
      24*SU2HaarLaplace.coordinateMass A := by
    calc
      _≤∑ p : Plaquette 4 (doubleIndex n),4*∑ i : Fin 4,‖a (linkAt p i)‖^2 := by
        apply Finset.sum_le_sum
        intro p _
        simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 4 => ‖a (linkAt p i)‖)
      _=24*SU2HaarLaplace.coordinateMass A := by
        rw [←Finset.mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => ‖a e‖^2)]
        rw [hm]
        ring
  have he : (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
      (rootedChart n V (t • A)))=(fun t => ∑ p,f p t) :=
    funext (fun t => SU2WilsonAssembly.ScaleTwo.totalAction_apply (doubleIndex n) _)
  rw [he,deriv2_sum f hf]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at hs
  have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0≤13*θ)
  linarith only [hs,hb]


end WilsonCurvature

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalCoercivity
