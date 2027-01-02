import Mettapedia.QuantumTheory.YangMills.WilsonConditionalOperatorBounds
/-!
# Spatial locality of the constructed Wilson reference Hessian

The physical plaquette derivative has weighted row and column bounds independent
of volume. Composing it with the ordered covariant principal kernel gives a root
operator. Its adjoint-symmetric part retains the real quadratic form without
assuming the principal kernel is self-adjoint at curved backgrounds.

The leading Hessian also retains the actual normalized-kernel and Haar correction.
It is Hermitian, has an explicit weighted row budget, and satisfies a counting
upper bound on regular fields. The inverse-rate calibration is a parameter
comparison. The complete Hessian comparison and its fixed-rate inverse are
proved in WilsonConditionalReferencePerturbation and WilsonConditionalReferenceInverse.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Metric WithLp
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedFourier SU2WilsonAveragedCartanJets SU2WilsonAveragedAlias
open SU2WilsonAveragedResolvent SU2WilsonAveragedConditionalLocality
open WilsonCurvatureTransport WilsonConditionalSourceVariance WilsonCycleSecondResponse
open WilsonKineticLocality WilsonKineticReference WilsonCovariantFourierProduct

lemma rootCoordinateL_single_norm (n : ℕ) (e : Link 4 (doubleIndex n))
    (i : RootIndex n) (v : Vector) :
    ‖rootCoordinateL n e (Pi.single i v)‖=if freeEdge n i=e then ‖v‖ else 0 := by
  rw [rootCoordinateL_norm]
  change extendFree n (fun k => ‖(Pi.single i v : Tangent n) k‖) e=_
  by_cases ht : IsTree e
  · rw [extendFree_tree n _ e ht]
    have hne : freeEdge n i≠e := by intro h;exact freeEdge_not_tree n i (h.symm ▸ ht)
    simp only [hne,ite_false]
  · obtain ⟨k,rfl⟩ := freeEdge_surjective n e ht
    rw [extendFree_freeEdge]
    simp only [Pi.single_apply,apply_ite,norm_zero,(freeEdge_injective n).eq_iff]
    by_cases h : i=k
    · subst k; simp only [ite_true]
    · simp only [h,Ne.symm h,ite_false]

/-- A root-coordinate block of the actual physical plaquette derivative. -/
def physicalBlock (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) : Vector →L[ℝ] ℍ :=
  (fderiv ℝ (physicalChord n V p) B).comp
    (ContinuousLinearMap.single ℝ (fun _ : RootIndex n => Vector) i)

@[simp] lemma physicalBlock_apply (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) (v : Vector) :
    physicalBlock n V B p i v=fderiv ℝ (physicalChord n V p) B (Pi.single i v) := rfl

def incidence (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) : ℝ :=
  ∑ a : Fin 4,if freeEdge n i=linkAt p a then 1 else 0

lemma incidence_nonneg (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) :
    0≤ incidence n p i := sum_nonneg (fun _ _ => by positivity)

lemma physicalBlock_norm_le (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) :
    ‖physicalBlock n V B p i‖≤ incidence n p i := by
  apply (physicalBlock n V B p i).opNorm_le_bound (incidence_nonneg n p i)
  intro v
  rw [physicalBlock_apply]
  have h := physicalChord_speed n V p B (Pi.single i v)
  simp_rw [rootCoordinateL_single_norm] at h
  exact h.trans_eq (by
    simp only [incidence,Finset.sum_mul,ite_mul,one_mul,zero_mul])

lemma incidence_row (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    (∑ i : RootIndex n,incidence n p i)≤4 := by
  have he (e : Link 4 (doubleIndex n)) :
      (∑ i : RootIndex n,if freeEdge n i=e then (1:ℝ) else 0)≤1 := by
    by_cases ht : IsTree e
    · have hne (i : RootIndex n) : freeEdge n i≠e := by intro h;exact freeEdge_not_tree n i (h.symm ▸ ht)
      simp only [hne,ite_false,sum_const_zero]
      norm_num
    · obtain ⟨k,rfl⟩ := freeEdge_surjective n e ht
      simp [(freeEdge_injective n).eq_iff]
  unfold incidence
  rw [sum_comm]
  exact (sum_le_sum (fun a _ => he (linkAt p a))).trans_eq (by norm_num)

lemma incidence_column (n : ℕ) (i : RootIndex n) :
    (∑ p : Plaquette 4 (doubleIndex n),incidence n p i)=6 := by
  unfold incidence
  rw [SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => if freeEdge n i=e then (1:ℝ) else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_one]

lemma physicalBlock_row (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) :
    (∑ i : RootIndex n,‖physicalBlock n V B p i‖)≤4 :=
  (sum_le_sum (fun i _ => physicalBlock_norm_le n V B p i)).trans (incidence_row n p)

lemma physicalBlock_column (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i : RootIndex n) :
    (∑ p : Plaquette 4 (doubleIndex n),‖physicalBlock n V B p i‖)≤6 :=
  (sum_le_sum (fun p _ => physicalBlock_norm_le n V B p i)).trans_eq (incidence_column n i)

def plaquetteOrigin (n : ℕ) (p : Plaquette 4 (doubleIndex n)) : Link 4 n :=
  halfLink (p.1,(0:Fin 4))

lemma incidence_distance (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n)
    (h : incidence n p i≠0) : dist (plaquetteOrigin n p) (rootOrigin n i)≤1 := by
  have hex : ∃ a : Fin 4,freeEdge n i=linkAt p a := by
    by_contra hh
    push Not at hh
    exact h (by simp only [incidence,hh,ite_false,sum_const_zero])
  obtain ⟨a,ha⟩ := hex
  change dist (halfLink (p.1,(0:Fin 4))) (halfLink (freeEdge n i))≤1
  exact (dist_halfLink_le _ _).trans (by
    rw [ha,dist_comm]
    exact support_distance_le_one p _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))

lemma physicalBlock_weighted (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) (η : ℝ) (hη : 0≤η) :
    Real.exp (η*dist (plaquetteOrigin n p) (rootOrigin n i))*‖physicalBlock n V B p i‖≤
      Real.exp η*incidence n p i := by
  by_cases hi : incidence n p i=0
  · have hz : ‖physicalBlock n V B p i‖=0 := le_antisymm ((physicalBlock_norm_le n V B p i).trans_eq hi) (norm_nonneg (physicalBlock n V B p i))
    simp only [hz,hi,mul_zero,le_refl]
  · have hd := mul_le_mul_of_nonneg_left (incidence_distance n p i hi) hη
    have he := Real.exp_le_exp.mpr (by simpa only [mul_one] using hd)
    exact mul_le_mul he (physicalBlock_norm_le n V B p i) (norm_nonneg (physicalBlock n V B p i)) (Real.exp_pos _).le

lemma physicalBlock_weighted_row (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (η : ℝ) (hη : 0≤η) :
    (∑ i : RootIndex n,Real.exp (η*dist (plaquetteOrigin n p) (rootOrigin n i))*
      ‖physicalBlock n V B p i‖)≤4*Real.exp η := by
  calc
    _≤∑ i : RootIndex n,Real.exp η*incidence n p i := sum_le_sum (fun i _ => physicalBlock_weighted n V B p i η hη)
    _≤Real.exp η*4 := by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (incidence_row n p) (Real.exp_pos _).le
    _=_ := by ring

lemma physicalBlock_weighted_column (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i : RootIndex n) (η : ℝ) (hη : 0≤η) :
    (∑ p : Plaquette 4 (doubleIndex n),Real.exp (η*dist (rootOrigin n i) (plaquetteOrigin n p))*
      ‖physicalBlock n V B p i‖)≤6*Real.exp η := by
  simp_rw [dist_comm (rootOrigin n i)]
  calc
    _≤∑ p : Plaquette 4 (doubleIndex n),Real.exp η*incidence n p i := sum_le_sum (fun p _ => physicalBlock_weighted n V B p i η hη)
    _=_ := by rw [←Finset.mul_sum,incidence_column];ring

lemma physicalDerivative_eq_blocks (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) :
    fderiv ℝ (physicalChord n V p) B A=∑ i : RootIndex n,physicalBlock n V B p i (A i) :=
  (ContinuousLinearMap.sum_comp_single ℝ (fun _ : RootIndex n => Vector) (fderiv ℝ (physicalChord n V p) B) A).symm

open SU2WilsonAveragedGaussianAnalytic WilsonKineticCalibration

/-- Weighted row and column budget of the ordered principal plaquette kernel. -/
def principalBudget : ℝ := 2*1107296256*exponentialVolumeBound 4 precisionRowRate

lemma principalBudget_nonneg : 0≤principalBudget := by
  unfold principalBudget
  have h := exponentialVolumeBound_ge_one precisionRowRate_pos
  positivity

lemma principalEntry_weighted_column {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (μ ν : Fin 4) (y : Site 4 n) :
    (∑ x : Site 4 n,Real.exp (precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4)))*
      ‖principalEntry j U μ ν x y‖)≤principalBudget := by
  have hp (x : Site 4 n) : Real.exp (precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4)))*
      ‖principalEntry j U μ ν x y‖≤2*1107296256*Real.exp
        (-precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4))) := by
    have h := mul_le_mul_of_nonneg_left (principalEntry_decay j U μ ν x y)
      (Real.exp_nonneg (precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4))))
    refine h.trans_eq ?_
    rw [dist_comm (x,(0:Fin 4)) (y,(0:Fin 4)),mul_left_comm,←Real.exp_add]
    congr 2
    unfold precisionRowRate
    ring
  calc
    _≤∑ x : Site 4 n,2*1107296256*Real.exp
        (-precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4))) := sum_le_sum (fun x _ => hp x)
    _=2*1107296256*∑ x : Site 4 n,Real.exp
        (-precisionRowRate*dist (y,(0:Fin 4)) (x,(0:Fin 4))) := by rw [mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (WilsonGaussianSourceLocality.site_exp_count n precisionRowRate_pos y) (by norm_num)

def principalPlaquette (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    (p q : Plaquette 4 (doubleIndex n)) : ℍ →L[ℝ] ℍ :=
  if p.2=q.2 then principalEntry j U p.2.1.1 p.2.1.2 p.1 q.1 else 0

lemma plaquetteOrigin_dist (n : ℕ) (p q : Plaquette 4 (doubleIndex n)) :
    dist (plaquetteOrigin n p) (plaquetteOrigin n q)≤
      dist (p.1,(0:Fin 4)) (q.1,(0:Fin 4)) := dist_halfLink_le _ _

lemma principalPlaquette_weighted_row (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 (doubleIndex n)) :
    (∑ q : Plaquette 4 (doubleIndex n),
      Real.exp (precisionRowRate*dist (plaquetteOrigin n p) (plaquetteOrigin n q))*
        ‖principalPlaquette n j U p q‖)≤principalBudget := by
  have hd (q : Plaquette 4 (doubleIndex n)) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (plaquetteOrigin_dist n p q) precisionRowRate_pos.le)
  calc
    _≤∑ q : Plaquette 4 (doubleIndex n),
        Real.exp (precisionRowRate*dist (p.1,(0:Fin 4)) (q.1,(0:Fin 4)))*
          ‖principalPlaquette n j U p q‖ :=
      sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hd q) (ContinuousLinearMap.opNorm_nonneg _))
    _=∑ y : Site 4 (doubleIndex n),Real.exp (precisionRowRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖principalEntry j U p.2.1.1 p.2.1.2 p.1 y‖ := by
      simp only [Fintype.sum_prod_type,principalPlaquette,apply_ite,ContinuousLinearMap.opNorm_zero,
        mul_zero]
      simp
    _≤_ := principalEntry_weighted_row j U p.2.1.1 p.2.1.2 p.1

lemma principalPlaquette_weighted_column (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    (q : Plaquette 4 (doubleIndex n)) :
    (∑ p : Plaquette 4 (doubleIndex n),
      Real.exp (precisionRowRate*dist (plaquetteOrigin n q) (plaquetteOrigin n p))*
        ‖principalPlaquette n j U p q‖)≤principalBudget := by
  have hd (p : Plaquette 4 (doubleIndex n)) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (plaquetteOrigin_dist n q p) precisionRowRate_pos.le)
  calc
    _≤∑ p : Plaquette 4 (doubleIndex n),
        Real.exp (precisionRowRate*dist (q.1,(0:Fin 4)) (p.1,(0:Fin 4)))*
          ‖principalPlaquette n j U p q‖ :=
      sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hd p) (ContinuousLinearMap.opNorm_nonneg _))
    _=∑ x : Site 4 (doubleIndex n),Real.exp (precisionRowRate*dist (q.1,(0:Fin 4)) (x,(0:Fin 4)))*
        ‖principalEntry j U q.2.1.1 q.2.1.2 x q.1‖ := by
      simp only [Fintype.sum_prod_type,principalPlaquette,apply_ite,ContinuousLinearMap.opNorm_zero,
        mul_zero]
      simp
    _≤_ := principalEntry_weighted_column j U q.2.1.1 q.2.1.2 q.1

lemma weighted_convolution {ι κ τ X : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [PseudoMetricSpace X] (x : ι → X) (y : κ → X) (z : τ → X)
    (A : ι → κ → ℝ) (B : κ → τ → ℝ) (hA0 : ∀ i k,0≤A i k) (hB0 : ∀ k l,0≤B k l)
    {η R S : ℝ} (hη : 0≤η) (hS : 0≤S)
    (hA : ∀ i,∑ k,Real.exp (η*dist (x i) (y k))*A i k≤R)
    (hB : ∀ k,∑ l,Real.exp (η*dist (y k) (z l))*B k l≤S) :
    ∀ i,∑ l,Real.exp (η*dist (x i) (z l))*(∑ k,A i k*B k l)≤R*S := by
  intro i
  have he (k : κ) (l : τ) : Real.exp (η*dist (x i) (z l))*(A i k*B k l)≤
      (Real.exp (η*dist (x i) (y k))*A i k)*(Real.exp (η*dist (y k) (z l))*B k l) := by
    have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle (x i) (y k) (z l)) hη)
    rw [mul_add,Real.exp_add] at hx
    exact (mul_le_mul_of_nonneg_right hx (mul_nonneg (hA0 i k) (hB0 k l))).trans_eq (by ring)
  calc
    _=∑ l,∑ k,Real.exp (η*dist (x i) (z l))*(A i k*B k l) := by simp only [mul_sum]
    _≤∑ l,∑ k,(Real.exp (η*dist (x i) (y k))*A i k)*(Real.exp (η*dist (y k) (z l))*B k l) :=
      sum_le_sum (fun l _ => sum_le_sum (fun k _ => he k l))
    _=∑ k,(Real.exp (η*dist (x i) (y k))*A i k)*(∑ l,Real.exp (η*dist (y k) (z l))*B k l) := by
      rw [sum_comm]
      simp only [mul_sum]
    _≤∑ k,(Real.exp (η*dist (x i) (y k))*A i k)*S :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hB k) (mul_nonneg (Real.exp_pos _).le (hA0 i k)))
    _=(∑ k,Real.exp (η*dist (x i) (y k))*A i k)*S := by rw [sum_mul]
    _≤R*S := mul_le_mul_of_nonneg_right (hA i) hS

/-- The principal plaquette kernel sandwiched between physical derivatives. -/
def principalRootBlock (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i k : RootIndex n) : Vector →L[ℝ] Vector :=
  ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
    (ContinuousLinearMap.adjoint (physicalBlock n V B p i)).comp
      ((principalPlaquette n j (rootedChart n V B) p q).comp (physicalBlock n V B q k))

lemma principalRootBlock_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ‖principalRootBlock n j V B i k‖≤
      ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
        ‖physicalBlock n V B p i‖*‖principalPlaquette n j (rootedChart n V B) p q‖*
          ‖physicalBlock n V B q k‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q _
  have h0 := ContinuousLinearMap.opNorm_comp_le
    (ContinuousLinearMap.adjoint (physicalBlock n V B p i))
    ((principalPlaquette n j (rootedChart n V B) p q).comp (physicalBlock n V B q k))
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (principalPlaquette n j (rootedChart n V B) p q) (physicalBlock n V B q k)
  rw [ContinuousLinearMap.adjoint.norm_map] at h0
  exact h0.trans ((mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _)).trans_eq (by ring))

lemma principalRootBlock_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖principalRootBlock n j V B i k‖)≤24*Real.exp (2*precisionRowRate)*principalBudget := by
  let X (p : Plaquette 4 (doubleIndex n)) (k : RootIndex n) := ‖physicalBlock n V B p k‖
  let Y (p q : Plaquette 4 (doubleIndex n)) := ‖principalPlaquette n j (rootedChart n V B) p q‖
  have hmid := weighted_convolution (plaquetteOrigin n) (plaquetteOrigin n) (rootOrigin n) Y X
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    precisionRowRate_pos.le (show 0≤4*Real.exp precisionRowRate by positivity)
    (principalPlaquette_weighted_row n j (rootedChart n V B))
    (fun p => physicalBlock_weighted_row n V B p precisionRowRate precisionRowRate_pos.le)
  have houter := weighted_convolution (rootOrigin n) (plaquetteOrigin n) (rootOrigin n)
    (fun i p => X p i) (fun p k => ∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k)
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    precisionRowRate_pos.le (mul_nonneg principalBudget_nonneg (by positivity))
    (fun i => physicalBlock_weighted_column n V B i precisionRowRate precisionRowRate_pos.le) hmid i
  calc
    _≤∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (principalRootBlock_norm_le n j V B i k) (Real.exp_pos _).le)
    _=(∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),X p i*(∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k))) := by
      simp only [mul_sum,mul_assoc]
    _≤(6*Real.exp precisionRowRate)*(principalBudget*(4*Real.exp precisionRowRate)) := houter
    _=_ := by rw [show 2*precisionRowRate=precisionRowRate+precisionRowRate by ring,Real.exp_add];ring

lemma principalRootBlock_weighted_column (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖principalRootBlock n j V B k i‖)≤24*Real.exp (2*precisionRowRate)*principalBudget := by
  let X (p : Plaquette 4 (doubleIndex n)) (k : RootIndex n) := ‖physicalBlock n V B p k‖
  let Y (p q : Plaquette 4 (doubleIndex n)) := ‖principalPlaquette n j (rootedChart n V B) q p‖
  have hn (k : RootIndex n) : ‖principalRootBlock n j V B k i‖≤
      ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k := by
    apply (principalRootBlock_norm_le n j V B k i).trans_eq
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    dsimp only [X,Y]
    ring
  have hmid := weighted_convolution (plaquetteOrigin n) (plaquetteOrigin n) (rootOrigin n) Y X
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    precisionRowRate_pos.le (show 0≤4*Real.exp precisionRowRate by positivity)
    (principalPlaquette_weighted_column n j (rootedChart n V B))
    (fun p => physicalBlock_weighted_row n V B p precisionRowRate precisionRowRate_pos.le)
  have houter := weighted_convolution (rootOrigin n) (plaquetteOrigin n) (rootOrigin n)
    (fun i p => X p i) (fun p k => ∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k)
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    precisionRowRate_pos.le (mul_nonneg principalBudget_nonneg (by positivity))
    (fun i => physicalBlock_weighted_column n V B i precisionRowRate precisionRowRate_pos.le) hmid i
  calc
    _≤∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hn k) (Real.exp_pos _).le)
    _=(∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),X p i*(∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k))) := by
      simp only [mul_sum,mul_assoc]
    _≤(6*Real.exp precisionRowRate)*(principalBudget*(4*Real.exp precisionRowRate)) := houter
    _=_ := by rw [show 2*precisionRowRate=precisionRowRate+precisionRowRate by ring,Real.exp_add];ring

/-- The adjoint-symmetric root operator, with the same real quadratic form. -/
def leadingBlock (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    Vector →L[ℝ] Vector :=
  (1/2:ℝ) • (principalRootBlock n j V B i k+ContinuousLinearMap.adjoint (principalRootBlock n j V B k i))

lemma leadingBlock_adjoint (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ContinuousLinearMap.adjoint (leadingBlock n j V B k i)=leadingBlock n j V B i k := by
  simp [leadingBlock,add_comm]

lemma leadingBlock_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ‖leadingBlock n j V B i k‖≤
      (1/2:ℝ)*(‖principalRootBlock n j V B i k‖+‖principalRootBlock n j V B k i‖) := by
  unfold leadingBlock
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])) (by norm_num)

lemma leadingBlock_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖leadingBlock n j V B i k‖)≤24*Real.exp (2*precisionRowRate)*principalBudget := by
  have h := sum_le_sum (fun k (_ : k∈(univ:Finset (RootIndex n))) =>
    mul_le_mul_of_nonneg_left (leadingBlock_norm_le n j V B i k)
      (Real.exp_pos (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))).le)
  have hr := principalRootBlock_weighted_row n j V B i
  have hc := principalRootBlock_weighted_column n j V B i
  have he : (∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ((1/2:ℝ)*(‖principalRootBlock n j V B i k‖+‖principalRootBlock n j V B k i‖)))=
      (1/2:ℝ)*((∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        ‖principalRootBlock n j V B i k‖)+
        (∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        ‖principalRootBlock n j V B k i‖)) := by
    simp only [mul_add,sum_add_distrib,mul_sum]
    ring
  rw [he] at h
  linarith only [h,hr,hc]

lemma finite_sandwich_form {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : κ → ι → E →L[ℝ] F) (P : κ → κ → F →L[ℝ] F) (A : ι → E) :
    (∑ i,∑ k,⟪A i,(∑ p,∑ q,(ContinuousLinearMap.adjoint (D p i)).comp
      ((P p q).comp (D q k))) (A k)⟫_ℝ)=
      ∑ p,∑ q,⟪∑ i,D p i (A i),P p q (∑ k,D q k (A k))⟫_ℝ := by
  simp only [_root_.sum_apply,ContinuousLinearMap.comp_apply,
    inner_sum,ContinuousLinearMap.adjoint_inner_right,map_sum,sum_inner]
  conv_rhs =>
    arg 2;ext p
    arg 2;ext q
    rw [sum_comm]
  let f (i k : ι) (p q : κ) : ℝ := ⟪D p i (A i),P p q (D q k (A k))⟫_ℝ
  change (∑ i,∑ k,∑ p,∑ q,f i k p q)=(∑ p,∑ q,∑ i,∑ k,f i k p q)
  calc
    _=∑ i,∑ p,∑ k,∑ q,f i k p q := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _=∑ p,∑ i,∑ k,∑ q,f i k p q := sum_comm
    _=_ := by
      apply sum_congr rfl
      intro p _
      calc
        _=∑ i,∑ q,∑ k,f i k p q := by
          apply sum_congr rfl
          intro i _
          exact sum_comm
        _=_ := sum_comm

lemma principalRootBlock_form (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,
      ⟪A i,principalRootBlock n j V B i k (A k)⟫_ℝ)=
    ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
      ⟪fderiv ℝ (physicalChord n V p) B A,
        principalPlaquette n j (rootedChart n V B) p q (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ := by
  calc
    _=∑ p,∑ q,⟪∑ i,physicalBlock n V B p i (A i),
        principalPlaquette n j (rootedChart n V B) p q (∑ k,physicalBlock n V B q k (A k))⟫_ℝ :=
      finite_sandwich_form (physicalBlock n V B) (principalPlaquette n j (rootedChart n V B)) A
    _=_ := by simp only [←physicalDerivative_eq_blocks]

lemma leadingBlock_form (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,leadingBlock n j V B i k (A k)⟫_ℝ)=
    ∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,principalRootBlock n j V B i k (A k)⟫_ℝ := by
  have he : (∑ i : RootIndex n,∑ k : RootIndex n,
      ⟪A i,ContinuousLinearMap.adjoint (principalRootBlock n j V B k i) (A k)⟫_ℝ)=
      ∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,principalRootBlock n j V B i k (A k)⟫_ℝ := by
    simp only [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact Finset.sum_comm
  simp only [leadingBlock,smul_apply,add_apply,
    real_inner_smul_right,inner_add_right,mul_add,sum_add_distrib,←Finset.mul_sum]
  rw [he]
  ring

lemma leadingBlock_principalFilter (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,leadingBlock n j V B i k (A k)⟫_ℝ)=
    ∑ pl : Plane 4,WilsonCovariantEnergy.pairing
      (fun x => fderiv ℝ (physicalChord n V (x,pl)) B A)
      (principalFilter j (rootedChart n V B) pl.1.1 pl.1.2
        (fun x => fderiv ℝ (physicalChord n V (x,pl)) B A)) := by
  rw [leadingBlock_form,principalRootBlock_form]
  have hpq (p q : Plaquette 4 (doubleIndex n)) :
      ⟪fderiv ℝ (physicalChord n V p) B A,
        principalPlaquette n j (rootedChart n V B) p q (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ=
      if p.2=q.2 then ⟪fderiv ℝ (physicalChord n V p) B A,
        principalEntry j (rootedChart n V B) p.2.1.1 p.2.1.2 p.1 q.1
          (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ else 0 := by
    unfold principalPlaquette
    split_ifs <;> simp
  simp_rw [hpq]
  simp only [Fintype.sum_prod_type,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [WilsonCovariantEnergy.pairing,principalFilter_entries,inner_sum]
  exact Finset.sum_comm

open WilsonCovariantEnergy WilsonCovariantPrincipalBound WilsonCovariantCommutator

lemma leadingBlock_form_abs_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ) :
    |∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,leadingBlock n j V B i k (A k)⟫_ℝ|≤
      24*(1024+wilsonReserve+3*defectBudget (doubleIndex n) θ)*
        (∑ i : RootIndex n,‖A i‖^2) := by
  let f (pl : Plane 4) (x : Site 4 (doubleIndex n)) := fderiv ℝ (physicalChord n V (x,pl)) B A
  let M := 1024+wilsonReserve+3*defectBudget (doubleIndex n) θ
  have hM : 0≤M := by
    dsimp only [M]
    positivity [wilsonReserve_pos,WilsonCovariantPrincipalBound.defectBudget_nonneg (doubleIndex n) hθ]
  have hr : WilsonCovariantCommutator.Regular (rootedChart n V B) θ :=
    WilsonCovariantCommutator.regular_of_plaquettes _ θ hθ hF
  have hp (pl : Plane 4) : |pairing (f pl) (principalFilter j (rootedChart n V B) pl.1.1 pl.1.2 (f pl))|≤
      M*WilsonCovariantEnergy.energy (f pl) := by
    apply (pairing_countingNorm_le _ _).trans
    have h := principalFilter_counting_bound j (rootedChart n V B) pl.1.1 pl.1.2 θ hθ hr (f pl)
    exact (mul_le_mul_of_nonneg_left h (countingNorm_nonneg _)).trans_eq (by rw [←countingNorm_sq];ring)
  have hm : (∑ pl : Plane 4,WilsonCovariantEnergy.energy (f pl))=physicalDerivativeMass n V B A := by
    unfold physicalDerivativeMass WilsonCovariantEnergy.energy
    rw [Fintype.sum_prod_type]
    exact sum_comm
  rw [leadingBlock_principalFilter]
  calc
    _≤∑ pl : Plane 4,|pairing (f pl) (principalFilter j (rootedChart n V B) pl.1.1 pl.1.2 (f pl))| := abs_sum_le_sum_abs _ _
    _≤∑ pl : Plane 4,M*WilsonCovariantEnergy.energy (f pl) := sum_le_sum (fun pl _ => hp pl)
    _=M*physicalDerivativeMass n V B A := by rw [←mul_sum,hm]
    _≤M*(24*∑ i : RootIndex n,‖A i‖^2) := mul_le_mul_of_nonneg_left (physicalDerivativeMass_le n V B A) hM
    _=_ := by ring

def unitFrame (a : Fin 3) : Vector := EuclideanSpace.single a 1

lemma unitFrame_norm (a : Fin 3) : ‖unitFrame a‖=1 := by simp [unitFrame]

/-- Scalar matrix in arbitrary local orthogonal colour frames. -/
def leadingMatrix (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ := fun ia ka =>
  (⟪e ia.1 (unitFrame ia.2),leadingBlock n j V B ia.1 ka.1 (e ka.1 (unitFrame ka.2))⟫_ℝ:ℂ)

lemma leadingMatrix_hermitian (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (leadingMatrix n j V B e).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨i,a⟩ ⟨k,b⟩
  simp only [leadingMatrix,Complex.star_def,Complex.conj_ofReal]
  refine congrArg Complex.ofReal ?_
  rw [←leadingBlock_adjoint n j V B k i,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

lemma leadingMatrix_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖leadingMatrix n j V B e ia ka‖≤‖leadingBlock n j V B ia.1 ka.1‖ := by
  rw [leadingMatrix,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤‖e ia.1 (unitFrame ia.2)‖*‖leadingBlock n j V B ia.1 ka.1 (e ka.1 (unitFrame ka.2))‖ :=
      abs_real_inner_le_norm _ _
    _≤‖e ia.1 (unitFrame ia.2)‖*(‖leadingBlock n j V B ia.1 ka.1‖*‖e ka.1 (unitFrame ka.2)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _=_ := by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,unitFrame_norm,unitFrame_norm,one_mul,mul_one]

lemma leadingMatrix_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖leadingMatrix n j V B e ia ka‖)≤72*Real.exp (2*precisionRowRate)*principalBudget := by
  calc
    _≤∑ ka : RootIndex n×Fin 3,
        Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
          ‖leadingBlock n j V B ia.1 ka.1‖ :=
      sum_le_sum (fun ka _ => mul_le_mul_of_nonneg_left (leadingMatrix_norm_le n j V B e ia ka) (Real.exp_pos _).le)
    _=3*(∑ k : RootIndex n,Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n k))*
        ‖leadingBlock n j V B ia.1 k‖) := by
      simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]
    _≤3*(24*Real.exp (2*precisionRowRate)*principalBudget) :=
      mul_le_mul_of_nonneg_left (leadingBlock_weighted_row n j V B ia.1) (by norm_num)
    _=_ := by ring

def leadingRowBudget : ℝ := 1000*principalBudget

lemma leadingRowBudget_nonneg : 0≤leadingRowBudget := mul_nonneg (by norm_num) principalBudget_nonneg

lemma leadingRowBudget_upper : leadingRowBudget≤(10:ℝ)^118 := by
  have hv : exponentialVolumeBound 4 precisionRowRate≤(10:ℝ)^105 := by
    apply le_trans (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1/(10:ℝ)^24) precisionRowRate_bounds.1)
    norm_num
  unfold leadingRowBudget principalBudget
  nlinarith only [hv]

lemma leadingMatrix_weighted_budget (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖leadingMatrix n j V B e ia ka‖)≤leadingRowBudget := by
  have he2 : Real.exp 2≤9 := by
    have h := mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le
    rw [←Real.exp_add] at h
    norm_num at h ⊢
    exact h
  have he : Real.exp (2*precisionRowRate)≤9 :=
    (Real.exp_le_exp.mpr (by linarith only [precisionRowRate_bounds.2])).trans he2
  apply (leadingMatrix_weighted_row n j V B e ia).trans
  unfold leadingRowBudget
  have h := mul_le_mul_of_nonneg_right he principalBudget_nonneg
  nlinarith only [h,principalBudget_nonneg]

def frameLift (n : ℕ) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (x : RootIndex n×Fin 3 → ℝ) : Tangent n := fun i => e i (toLp 2 (fun a => x (i,a)))

lemma frameLift_mass (n : ℕ) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (x : RootIndex n×Fin 3 → ℝ) :
    (∑ i : RootIndex n,‖frameLift n e x i‖^2)=∑ ia : RootIndex n×Fin 3,x ia^2 := by
  simp only [frameLift,LinearIsometryEquiv.norm_map,PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]

lemma frameLift_eq_sum (n : ℕ) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (x : RootIndex n×Fin 3 → ℝ) (i : RootIndex n) :
    frameLift n e x i=∑ a : Fin 3,x (i,a) • e i (unitFrame a) := by
  rw [frameLift]
  simp_rw [←map_smul]
  rw [←map_sum]
  congr 1
  ext a
  simp [unitFrame,Pi.single_apply]

open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

lemma leadingMatrix_real_quadratic (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    quadratic (leadingMatrix n j V B e) (realEmbed x)=
      ∑ i : RootIndex n,∑ k : RootIndex n,
        ⟪frameLift n e x i,leadingBlock n j V B i k (frameLift n e x k)⟫_ℝ := by
  simp only [quadratic,leadingMatrix,realEmbed,Matrix.mulVec,dotProduct,
    Complex.re_sum,Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Fintype.sum_prod_type,
    frameLift_eq_sum,map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

lemma leadingMatrix_real_bound (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (x : RootIndex n×Fin 3 → ℝ) :
    |quadratic (leadingMatrix n j V B e) (realEmbed x)|≤
      24*(1024+wilsonReserve+3*defectBudget (doubleIndex n) θ)*∑ ia : RootIndex n×Fin 3,x ia^2 := by
  rw [leadingMatrix_real_quadratic]
  have h := leadingBlock_form_abs_le n j V B (frameLift n e x) hθ hF
  rw [frameLift_mass] at h
  exact h

lemma leadingMatrix_quadratic_bound (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (z : RootIndex n×Fin 3 → ℂ) :
    |quadratic (leadingMatrix n j V B e) z|≤
      24*(1024+wilsonReserve+3*defectBudget (doubleIndex n) θ)*∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := by
  have hreal (ia ka : RootIndex n×Fin 3) : (leadingMatrix n j V B e ia ka).im=0 := rfl
  rw [quadratic_real_split _ hreal]
  have hr := leadingMatrix_real_bound n j V B e hθ hF (fun ia => (z ia).re)
  have hi := leadingMatrix_real_bound n j V B e hθ hF (fun ia => (z ia).im)
  have hmass := Mettapedia.ProbabilityTheory.GaussianRealRows.complex_mass z
  exact (abs_add_le _ _).trans ((add_le_add hr hi).trans_eq (by rw [hmass];ring))

lemma leadingMatrix_small_defect_upper (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (hd : defectBudget (doubleIndex n) θ≤1) (z : RootIndex n×Fin 3 → ℂ) :
    |quadratic (leadingMatrix n j V B e) z|≤24672*∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := by
  apply (leadingMatrix_quadratic_bound n j V B e hθ hF z).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  have hreserve : wilsonReserve≤1 := by norm_num [wilsonReserve]
  linarith only [hreserve,hd]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality

open scoped ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedResolvent SU2WilsonAveragedConditionalLocality
open WilsonCurvatureTransport WilsonConditionalCenter WilsonConditionalSources WilsonConditionalOperatorBounds
open WilsonKineticCalibration Mettapedia.ProbabilityTheory.LocalConvexity
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

lemma chartCorrection_eq_source (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) :
    chartCorrection n β α V=sourceHamiltonian n β α V univ 1 := by
  funext X
  have hs : selectedEnergy n V univ X=
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V X) := by
    simp only [selectedEnergy,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    rfl
  simp only [chartCorrection,sourceHamiltonian,hamiltonian,one_mul,hs]

lemma chartCorrection_contDiffAt (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (chartCorrection n β α V) B := by
  rw [chartCorrection_eq_source]
  exact contDiffAt_sourceHamiltonian n β α V univ 1 B hr hrsmall hB

lemma chartCorrection_hessian_eq (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B A C : Tangent n) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r) :
    fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B A C=
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A C-
        β*fderiv ℝ (fderiv ℝ (selectedEnergy n V univ)) B A C := by
  have hH := contDiffAt_hamiltonian n β α V B hr hrsmall hB
  have hS : ContDiffAt ℝ 2 (selectedEnergy n V univ) B :=
    ((contDiff_selectedEnergy n V univ).of_le (by simp)).contDiffAt
  have he : chartCorrection n β α V=
      (hamiltonian n β α V)-(fun X : Tangent n => β • selectedEnergy n V univ X) := by
    rw [chartCorrection_eq_source]
    funext X
    simp only [sourceHamiltonian,one_mul,Pi.sub_apply,smul_eq_mul]
  rw [he]
  have hscale : ContDiffAt ℝ 2 (fun X : Tangent n => β • selectedEnergy n V univ X) B := hS.const_smul β
  have hh := iteratedFDeriv_sub_apply hH hscale
  rw [iteratedFDeriv_const_smul_apply' (a:=β) hS] at hh
  have he := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ => L ![A,C]) hh
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

lemma chartCorrection_hessian_bound (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) :
    |fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B A A|≤
      β*(sharpHessianUpper+9648)*mass A := by
  rw [chartCorrection_hessian_eq n β α V B A A hr hrsmall hB]
  have hh := hamiltonian_hessian_upper_sharp n hα hα8 hβ hr hrsmall V B A hB
  have hs := selectedEnergy_hessian_bound n V univ B A (fun i => (hB i).trans (by linarith))
  have hβ0 : 0≤β := by linarith
  have he : |β*fderiv ℝ (fderiv ℝ (selectedEnergy n V univ)) B A A|≤β*(9648*mass A) := by
    rw [abs_mul,abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left hs hβ0
  exact (abs_sub _ _).trans ((add_le_add hh he).trans_eq (by ring))

lemma chartCorrection_hessian_range (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : Tangent n) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (i k : RootIndex n) (hd : 4<dist (rootOrigin n i) (rootOrigin n k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B (Pi.single i u) (Pi.single k v)=0 := by
  rw [chartCorrection_hessian_eq n β α V B _ _ hr hrsmall hB,
    hamiltonian_hessian_range n β α V B hr hrsmall hB i k hd u v,
    selectedEnergy_hessian_range n V univ B i k hd u v,mul_zero,sub_zero]

lemma chartCorrection_hessian_entry (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (i k : RootIndex n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B (Pi.single i u) (Pi.single k v)|≤
      (if dist (rootOrigin n i) (rootOrigin n k)≤4 then 2*β*(sharpHessianUpper+9648) else 0)*‖u‖*‖v‖ := by
  by_cases hd : dist (rootOrigin n i) (rootOrigin n k)≤4
  · rw [ite_eq_left hd]
    have hc := chartCorrection_contDiffAt n β α V B hr hrsmall hB
    have hM : 0≤β*(sharpHessianUpper+9648) := by
      unfold sharpHessianUpper
      positivity [show 0≤β by linarith]
    have h := bilinear_single_bound (fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B) hM
      (fun A C => (hc.isSymmSndFDerivAt (by norm_num)).eq A C)
      (fun A => chartCorrection_hessian_bound n hα hα8 hβ hr hrsmall V B A hB) i k u v
    simpa only [mul_assoc] using h
  · rw [ite_eq_right hd,zero_mul,zero_mul,
      chartCorrection_hessian_range n β α V B hr hrsmall hB i k (lt_of_not_ge hd) u v,abs_zero]

def bilinearMatrix (n : ℕ) (D : Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  fun ia ka => (D (Pi.single ia.1 (e ia.1 (unitFrame ia.2))) (Pi.single ka.1 (e ka.1 (unitFrame ka.2))):ℂ)

lemma bilinearMatrix_hermitian (n : ℕ) (D : Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ)
    (hsym : ∀ A C,D A C=D C A) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    (bilinearMatrix n D e).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro ia ka
  simp only [bilinearMatrix,Complex.star_def,Complex.conj_ofReal]
  rw [hsym]

lemma frameLift_eq_columns (n : ℕ) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (x : RootIndex n×Fin 3 → ℝ) :
    frameLift n e x=∑ ia : RootIndex n×Fin 3,x ia • Pi.single ia.1 (e ia.1 (unitFrame ia.2)) := by
  ext i a
  simp [Fintype.sum_prod_type,Pi.single_apply,frameLift_eq_sum]

lemma bilinearMatrix_real_quadratic (n : ℕ) (D : Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    quadratic (bilinearMatrix n D e) (realEmbed x)=D (frameLift n e x) (frameLift n e x) := by
  rw [frameLift_eq_columns]
  simp only [quadratic,bilinearMatrix,realEmbed,Matrix.mulVec,dotProduct,
    Complex.re_sum,Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,map_sum,map_smul,
    _root_.sum_apply,smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ia _
  apply sum_congr rfl
  intro ka _
  ring

/-- The actual normalized-kernel and Haar Hessian divided by the coupling. -/
def correctionMatrix (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  (β⁻¹:ℝ) • bilinearMatrix n (fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B) e

def correctionRowBudget : ℝ :=
  294*(sharpHessianUpper+9648)*Real.exp (4*(precisionRowRate+1))*exponentialVolumeBound 4 1

lemma correctionRowBudget_nonneg : 0≤correctionRowBudget := by
  unfold correctionRowBudget sharpHessianUpper exponentialVolumeBound
  positivity

lemma correctionMatrix_entry_bound (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖correctionMatrix n β α V B e ia ka‖≤
      if dist (rootOrigin n ia.1) (rootOrigin n ka.1)≤4 then 2*(sharpHessianUpper+9648) else 0 := by
  have hb : 0<β := by linarith
  have h := chartCorrection_hessian_entry n hα hα8 hβ hr hrsmall V B hB ia.1 ka.1
    (e ia.1 (unitFrame ia.2)) (e ka.1 (unitFrame ka.2))
  simp only [LinearIsometryEquiv.norm_map,unitFrame_norm,mul_one] at h
  simp only [correctionMatrix,Matrix.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hb.le),bilinearMatrix] at ⊢
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb.le)).trans_eq
  split_ifs
  · field_simp [hb.ne']
  · ring

lemma correctionMatrix_hermitian (n : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    (correctionMatrix n β α V B e).IsHermitian := by
  have hc := chartCorrection_contDiffAt n β α V B hr hrsmall hB
  have hh := bilinearMatrix_hermitian n _ (fun A C => (hc.isSymmSndFDerivAt (by norm_num)).eq A C) e
  apply hh.smul
  rfl

lemma correctionMatrix_weighted_row (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖correctionMatrix n β α V B e ia ka‖)≤correctionRowBudget := by
  have hC : 0≤2*(sharpHessianUpper+9648) := by unfold sharpHessianUpper;positivity
  have ht (ka : RootIndex n×Fin 3) :
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖correctionMatrix n β α V B e ia ka‖≤
      (2*(sharpHessianUpper+9648)*Real.exp (4*(precisionRowRate+1)))*
        Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
    have h := mul_le_mul_of_nonneg_left
      (correctionMatrix_entry_bound n hα hα8 hβ hr hrsmall V B hB e ia ka)
      (Real.exp_pos (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))).le
    apply h.trans
    split_ifs with hd
    · have he : Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))≤
          Real.exp (4*(precisionRowRate+1))*Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hd (show 0≤precisionRowRate+1 by positivity [precisionRowRate_pos])
        nlinarith only [hh]
      exact (mul_le_mul_of_nonneg_right he hC).trans_eq (by ring)
    · simp only [mul_zero]
      positivity
  have hm : (∑ ka : RootIndex n×Fin 3,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)))≤
      147*exponentialVolumeBound 4 1 := by
    have h := root_weight_sum n ia.1 (by norm_num : (0:ℝ)<1)
    simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,←Finset.mul_sum]
    change 3*(∑ k : RootIndex n,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n k)))≤_
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3 by norm_num)
    convert! hh using 1
    · simp only [rootOrigin,neg_mul,one_mul]
    · ring
  calc
    _≤∑ ka : RootIndex n×Fin 3,
      (2*(sharpHessianUpper+9648)*Real.exp (4*(precisionRowRate+1)))*
        Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := sum_le_sum (fun ka _ => ht ka)
    _=(2*(sharpHessianUpper+9648)*Real.exp (4*(precisionRowRate+1)))*
        (∑ ka : RootIndex n×Fin 3,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1))) := by rw [mul_sum]
    _≤(2*(sharpHessianUpper+9648)*Real.exp (4*(precisionRowRate+1)))*
        (147*exponentialVolumeBound 4 1) := mul_le_mul_of_nonneg_left hm (by positivity)
    _=_ := by unfold correctionRowBudget;ring

lemma correctionRowBudget_upper : correctionRowBudget≤(10:ℝ)^24 := by
  have hv : exponentialVolumeBound 4 1≤(10:ℝ)^5 := by
    apply le_trans (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1) (le_refl (1:ℝ)))
    norm_num
  have he2 : Real.exp 2≤9 := by
    have h := mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le
    rw [←Real.exp_add] at h
    norm_num at h ⊢
    exact h
  have hM : sharpHessianUpper+9648≤(10:ℝ)^7 := by unfold sharpHessianUpper;nlinarith only [he2]
  have he : Real.exp (4*(precisionRowRate+1))≤(10:ℝ)^4 := by
    have hh : Real.exp 8≤(3:ℝ)^8 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 8
      simpa only [←Real.exp_nat_mul,mul_one,Nat.cast_ofNat] using h
    exact (Real.exp_le_exp.mpr (by linarith only [precisionRowRate_bounds.2])).trans (hh.trans (by norm_num))
  have hV0 : 0≤exponentialVolumeBound 4 1 := (show (0:ℝ)≤1 by norm_num).trans (exponentialVolumeBound_ge_one (by norm_num))
  have hprod := mul_le_mul hM he (Real.exp_pos _).le (by norm_num : (0:ℝ)≤(10:ℝ)^7)
  have hprod' := mul_le_mul hprod hv hV0 (by norm_num : (0:ℝ)≤(10:ℝ)^7*(10:ℝ)^4)
  unfold correctionRowBudget
  nlinarith only [hprod']

/-- The symmetric principal form plus the actual kernel and Haar correction. -/
def leadingHessianMatrix (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  leadingMatrix n j V B e+correctionMatrix n β α V B e

lemma leadingHessianMatrix_hermitian (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    (leadingHessianMatrix n j β α V B e).IsHermitian :=
  (leadingMatrix_hermitian n j V B e).add (correctionMatrix_hermitian n β α V B hr hrsmall hB e)

def leadingHessianRowBudget : ℝ := leadingRowBudget+correctionRowBudget

lemma leadingHessianRowBudget_nonneg : 0≤leadingHessianRowBudget :=
  add_nonneg leadingRowBudget_nonneg correctionRowBudget_nonneg

lemma leadingHessianRowBudget_upper : leadingHessianRowBudget≤(10:ℝ)^120 := by
  unfold leadingHessianRowBudget
  linarith only [leadingRowBudget_upper,correctionRowBudget_upper]

/-- Volume-, depth- and frame-independent weighted rows on the regular root chart. -/
lemma leadingHessianMatrix_weighted_row (n j : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖leadingHessianMatrix n j β α V B e ia ka‖)≤leadingHessianRowBudget := by
  have h := sum_le_sum (fun ka (_ : ka∈(univ:Finset (RootIndex n×Fin 3))) =>
    mul_le_mul_of_nonneg_left (norm_add_le (leadingMatrix n j V B e ia ka) (correctionMatrix n β α V B e ia ka))
      (Real.exp_pos (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))).le)
  simp only [mul_add,sum_add_distrib] at h
  exact h.trans (add_le_add (leadingMatrix_weighted_budget n j V B e ia)
    (correctionMatrix_weighted_row n hα hα8 hβ hr hrsmall V B hB e ia))

lemma correctionMatrix_real_bound (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    |quadratic (correctionMatrix n β α V B e) (realEmbed x)|≤
      (sharpHessianUpper+9648)*∑ ia : RootIndex n×Fin 3,x ia^2 := by
  have hb : 0<β := by linarith
  rw [correctionMatrix,quadratic_real_scale,bilinearMatrix_real_quadratic,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr hb.le)]
  have h := chartCorrection_hessian_bound n hα hα8 hβ hr hrsmall V B (frameLift n e x) hB
  rw [show mass (frameLift n e x)=∑ ia : RootIndex n×Fin 3,x ia^2 from frameLift_mass n e x] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb.le)).trans_eq (by field_simp [hb.ne'])

lemma correctionMatrix_quadratic_bound (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (z : RootIndex n×Fin 3 → ℂ) :
    |quadratic (correctionMatrix n β α V B e) z|≤
      (sharpHessianUpper+9648)*∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := by
  have hreal (ia ka : RootIndex n×Fin 3) : (correctionMatrix n β α V B e ia ka).im=0 := by
    simp [correctionMatrix,bilinearMatrix]
  rw [quadratic_real_split _ hreal]
  have hr' := correctionMatrix_real_bound n hα hα8 hβ hr hrsmall V B hB e (fun ia => (z ia).re)
  have hi' := correctionMatrix_real_bound n hα hα8 hβ hr hrsmall V B hB e (fun ia => (z ia).im)
  have hm := Mettapedia.ProbabilityTheory.GaussianRealRows.complex_mass z
  exact (abs_add_le _ _).trans ((add_le_add hr' hi').trans_eq (by rw [hm];ring))

/-- A counting upper bound; it supplies no lower gap. -/
lemma leadingHessianMatrix_quadratic_upper (n j : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (hd : WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ≤1)
    (z : RootIndex n×Fin 3 → ℂ) :
    |quadratic (leadingHessianMatrix n j β α V B e) z|≤referenceHessianUpper*∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := by
  have he : quadratic (leadingHessianMatrix n j β α V B e) z=
      quadratic (leadingMatrix n j V B e) z+quadratic (correctionMatrix n β α V B e) z := by
    simp only [leadingHessianMatrix,quadratic,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
  rw [he]
  have hp := leadingMatrix_small_defect_upper n j V B e hθ hF hd z
  have hc := correctionMatrix_quadratic_bound n hα hα8 hβ hr hrsmall V B hB e z
  have hmass : 0≤∑ ia : RootIndex n×Fin 3,‖z ia‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  apply (abs_add_le _ _).trans
  unfold referenceHessianUpper
  nlinarith only [hp,hc,hmass]

open WilsonKineticReference SU2WilsonAveragedStiffness SU2WilsonAveragedGaussianAnalytic
open WilsonGaussianSourceLocality Mettapedia.ProbabilityTheory.LocalizedResolvent
open Mettapedia.Analysis

private lemma reference_upper_bounds : 1≤referenceHessianUpper+1 ∧ referenceHessianUpper+1≤9000000 := by
  have he2 : Real.exp 2≤9 := by
    have h := mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le
    rw [←Real.exp_add] at h
    norm_num at h ⊢
    exact h
  unfold referenceHessianUpper sharpHessianUpper
  constructor
  · linarith only [Real.exp_pos 2]
  · linarith only [he2]

private lemma conditionalRate_lower_sharp : (1:ℝ)/(10:ℝ)^7≤uniformConditionalRate 4 := by
  rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  have hp0 := Real.two_le_pi
  have hp1 := Real.pi_le_four
  have hden : 0<(4+32)*(65536+32/(4:ℝ))*Real.pi^2 := by positivity
  apply (le_div_iff₀ hden).mpr
  have hh : Real.pi^2≤16 := by nlinarith only [hp0,hp1]
  norm_num only at *
  nlinarith only [hh]

lemma referenceLeadingInverseRate_lower {C : ℝ} (hC : 0≤C) (hCup : C≤(10:ℝ)^120) :
    precisionRowRate/(10:ℝ)^18≤
      inverseDecayRate (uniformConditionalRate 4/8) (referenceHessianUpper+1) precisionRowRate C := by
  let γ := uniformConditionalRate 4
  let M := referenceHessianUpper+1
  let q := 1-(γ/8)/M
  let A := 1+C/M
  have hg0 : 0<γ := uniformConditionalRate_pos (by norm_num)
  have hg : (1:ℝ)/(10:ℝ)^7≤γ := conditionalRate_lower_sharp
  have hg1 : γ≤1 := conditionalRate_bounds.2
  have hM1 : 1≤M := reference_upper_bounds.1
  have hM9 : M≤9000000 := reference_upper_bounds.2
  have hM0 : 0<M := by linarith
  have hq : (1/2:ℝ)≤q := by
    have hh : (γ/8)/M≤1/2 := (div_le_iff₀ hM0).mpr (by linarith only [hg1,hM1])
    dsimp only [q]
    linarith only [hh]
  have hq0 : 0<q := lt_of_lt_of_le (by norm_num) hq
  have hq1 : q<1 := by dsimp only [q];linarith only [div_pos (div_pos hg0 (by norm_num : (0:ℝ)<8)) hM0]
  have hA : 1≤A := by dsimp only [A];linarith only [div_nonneg hC hM0.le]
  have hlq : (1:ℝ)/(8*9000000*(10:ℝ)^7)≤-Real.log q := by
    have hh := Real.log_le_sub_one_of_pos hq0
    have hsmall : (1:ℝ)/(8*9000000*(10:ℝ)^7)≤(γ/8)/M := by
      apply (le_div_iff₀ hM0).mpr
      nlinarith only [hg,hM9]
    dsimp only [q] at hh
    linarith only [hh,hsmall]
  have hlq1 : -Real.log q≤1 := by
    have hh := Real.one_sub_inv_le_log_of_pos hq0
    have hi : q⁻¹≤2 := by rw [←one_div];exact (div_le_iff₀ hq0).mpr (by linarith only [hq])
    linarith only [hh,hi]
  have hAup : A≤(10:ℝ)^121 := by
    have hh : C/M≤C := div_le_self hC hM1
    dsimp only [A]
    linarith only [hh,hCup]
  have hexp : (10:ℝ)^121≤Real.exp 512 := by
    have hh : (2:ℝ)^512≤Real.exp 512 := by
      have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 512
      simpa only [←Real.exp_nat_mul,mul_one,Nat.cast_ofNat] using hp
    have hp : (10:ℝ)^121≤(16:ℝ)^121 := pow_le_pow_left₀ (by norm_num) (by norm_num) 121
    have hp' : (16:ℝ)^121=(2:ℝ)^(4*121) := by rw [show (16:ℝ)=2^4 by norm_num,pow_mul]
    rw [hp'] at hp
    exact hp.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 4*121≤512)).trans hh)
  have hlogA : Real.log A≤512 :=
    (Real.log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) hA)).mpr (hAup.trans hexp)
  have hd0 : 0<2*(Real.log A-Real.log q) := by
    have hh := Real.log_nonneg hA
    have hh' := Real.log_neg hq0 hq1
    linarith only [hh,hh']
  have hd : 2*(Real.log A-Real.log q)≤1026 := by linarith only [hlogA,hlq1]
  change precisionRowRate/(10:ℝ)^18≤decayFraction q A*precisionRowRate
  unfold decayFraction
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd0).mpr
  have hp := mul_le_mul_of_nonneg_right hlq precisionRowRate_pos.le
  have hm := mul_le_mul_of_nonneg_left hd
    (show 0≤precisionRowRate/(10:ℝ)^18 by positivity [precisionRowRate_pos])
  nlinarith only [hp,hm,precisionRowRate_pos.le]

lemma frozenSpatialRate_le_referenceLeadingRate {C : ℝ} (hC : 0≤C) (hCup : C≤(10:ℝ)^120) :
    2*frozenSpatialRate≤
      inverseDecayRate (uniformConditionalRate 4/8) (referenceHessianUpper+1) precisionRowRate C := by
  have hf : frozenSpatialRate≤factorDecayRate/1024 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr : factorRadius≤wilsonReserve*precisionRadius/(8*1107296256) := min_le_right _ _
  have hd : factorDecayRate≤precisionDecayRate*wilsonReserve/(8*1107296256) := by
    unfold factorDecayRate precisionDecayRate
    have h := div_le_div_of_nonneg_right hr (show 0≤2*Real.pi by positivity)
    exact h.trans_eq (by ring)
  have hprec : 0≤precisionDecayRate := precisionDecayRate_pos.le
  have hsmall : (precisionDecayRate*wilsonReserve/(8*1107296256))/512≤precisionRowRate/(10:ℝ)^18 := by
    unfold precisionRowRate wilsonReserve
    nlinarith only [hprec]
  exact (show 2*frozenSpatialRate≤precisionRowRate/(10:ℝ)^18 by linarith only [hf,hd,hsmall]).trans
    (referenceLeadingInverseRate_lower hC hCup)


/-- The existing inverse theorem would retain twice the frozen spatial rate
with these parameters. Its matrix lower-gap hypothesis is not asserted here. -/
lemma leadingHessian_rate_calibration :
    2*frozenSpatialRate≤ inverseDecayRate (uniformConditionalRate 4/8)
      (referenceHessianUpper+1) precisionRowRate leadingHessianRowBudget :=
  frozenSpatialRate_le_referenceLeadingRate leadingHessianRowBudget_nonneg leadingHessianRowBudget_upper

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality
