import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
/-!
# Spatial weights for actual averaged Wilson histories

The adjoint of the literal four-face rectangle stencil is positive and
preserves the constant weight one. Its exact pairing identity gives a
weighted coherent-action reserve with leading coefficient one. Quartic
curvature and both ordered tangent differences are retained.

Iterating this positive operator preserves spatial partitions at every
depth. Each actual soft gap is assigned by the six-plaquette incidence
at its link. The resulting localized finest action and all actual soft
penalties sum exactly to the original nonlinear history action.

For a weight rooted at one coarse plaquette, finest-action support lies
within distance `2 * (2^j - 1)` of its scaled base point at depth `j`.
Thus the support radius in original lattice units is less than two,
independently of volume and depth. These exact geometric and cost
identities do not supply the still-required local coercivity inequality
or the identity-reference relative Haar entropy estimate.

The positive cubic-payment operator `polarCubicPull` has norm at most
`2^40` on weights between zero and one. Its fine curvature lies within
six fine steps of an actual coarse support. Paths, six-plaquette link
shares and eight-face gauge-comparison neighborhoods remain explicit.
The nonlinear weighted estimate is in `SU2WilsonAveragedLocalStability`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration

lemma sum_fiber_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (a : ι → ℝ) (v : κ → ℝ) :
    (∑k : κ,(∑i : ι,if f i=k then a i else 0)*v k)=∑i : ι,a i*v (f i) := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he (k : κ) : (if f i=k then a i*v k else 0)=(if k=f i then a i*v k else 0) := by
    by_cases h:k=f i <;> simp [h,eq_comm]
  simp_rw [he]
  simp only [sum_ite_eq',mem_univ,ite_true]

/-- Positive adjoint of the actual four-face rectangle stencil. -/
def rectanglePull {n : ℕ} (w : Plaquette 4 n → ℝ) (q : Plaquette 4 (doubleIndex n)) : ℝ :=
  (1/4:ℝ)*∑p : Plaquette 4 n,∑b : PathIndex,∑i : Fin 4,
    if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w p else 0

lemma rectanglePull_nonneg {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (q : Plaquette 4 (doubleIndex n)) : 0≤rectanglePull w q := by
  unfold rectanglePull
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun p _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split_ifs;exact hw p;exact le_rfl)))

lemma rectanglePull_pairing {n : ℕ} (w : Plaquette 4 n → ℝ)
    (f : Plaquette 4 (doubleIndex n) → ℝ) :
    (∑q,rectanglePull w q*f q)=
      (1/4:ℝ)*∑p : Plaquette 4 n,∑b : PathIndex,∑i : Fin 4,
        w p*f (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) := by
  simp only [rectanglePull,mul_assoc,sum_mul,←mul_sum]
  rw [sum_comm]
  apply congrArg ((1/4:ℝ)*·)
  apply sum_congr rfl
  intro p _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul]
  have he (x : Plaquette 4 (doubleIndex n)) :
      (if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=x then w p*f x else 0)=
      (if x=rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i then w p*f x else 0) := by
    by_cases hx : x=rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i <;> simp [hx,eq_comm]
  simp_rw [he]
  simp only [sum_ite_eq',mem_univ,ite_true]

lemma rectanglePull_one {n : ℕ} (q : Plaquette 4 (doubleIndex n)) :
    rectanglePull (fun _ : Plaquette 4 n=>(1:ℝ)) q=1 := by
  have h:=sum_rectangleSources (fun r : Plaquette 4 (doubleIndex n)=>if r=q then (1:ℝ) else 0)
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  unfold rectanglePull
  nlinarith only [h]

lemma rectanglePull_add {n : ℕ} (w v : Plaquette 4 n → ℝ) :
    rectanglePull (fun p=>w p+v p)=fun q=>rectanglePull w q+rectanglePull v q := by
  funext q
  simp only [rectanglePull]
  have h (p : Plaquette 4 n) (b : PathIndex) (i : Fin 4) :
      (if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w p+v p else 0)=
      (if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w p else 0)+
      (if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then v p else 0) := by split_ifs <;> ring
  simp_rw [h,sum_add_distrib,mul_add]

lemma rectanglePull_mono {n : ℕ} {w v : Plaquette 4 n → ℝ} (h : ∀p,w p≤v p) :
    ∀q,rectanglePull w q≤rectanglePull v q := by
  intro q
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro i _
  split_ifs
  · exact h p
  · rfl

lemma rectanglePull_bounds {n : ℕ} {w : Plaquette 4 n → ℝ}
    (hw0 : ∀p,0≤w p) (hw1 : ∀p,w p≤1) (q : Plaquette 4 (doubleIndex n)) :
    0≤rectanglePull w q ∧ rectanglePull w q≤1 := by
  constructor
  · exact rectanglePull_nonneg hw0 q
  · simpa only [rectanglePull_one] using rectanglePull_mono hw1 q

lemma rectanglePull_partition {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1)
    (q : Plaquette 4 (doubleIndex n)) : (∑a,rectanglePull (w a) q)=1 := by
  have h (p : Plaquette 4 n) (b : PathIndex) (i : Fin 4) :
      (∑a : ι,if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w a p else 0)=
      (if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then (1:ℝ) else 0) := by
    split_ifs <;> simp only [hw,sum_const_zero]
  rw [←rectanglePull_one q]
  simp only [rectanglePull,←mul_sum]
  apply congrArg ((1/4:ℝ)*·)
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp_rw [h]


def weightedCoherentAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : ℝ :=
  (1/2:ℝ)*∑p,w p*‖coherentChord U p‖^2

def weightedLoopAction {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : ℝ :=
  (1/16:ℝ)*∑p,w p*∑b : PathIndex,potential (coherentLoop U p b)

def weightedTangentDissipation {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : ℝ :=
  (1/16:ℝ)*∑p,w p*∑b : PathIndex,
    (‖(quaternion (transportedFace U p b 0)).im-(quaternion (transportedFace U p b 1)).im‖^2+
      ‖(quaternion (transportedFace U p b 2)).im-(quaternion (transportedFace U p b 3)).im‖^2)

lemma weightedCoherentAction_le_loop {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) : weightedCoherentAction U w≤weightedLoopAction U w := by
  have hp (p : Plaquette 4 n) :
      (1/2:ℝ)*‖coherentChord U p‖^2≤(1/16:ℝ)*∑b : PathIndex,potential (coherentLoop U p b) := by
    have hv:=SU2WilsonAveragedHessian.variance_nonneg (fun b=>quaternion (coherentLoop U p b)-1)
    have he : average (fun b=>quaternion (coherentLoop U p b)-1)=coherentChord U p := by
      rw [average_sub,average_const]
      rfl
    change 0≤(1/16:ℝ)*∑b,‖quaternion (coherentLoop U p b)-1‖^2-
      ‖average (fun b=>quaternion (coherentLoop U p b)-1)‖^2 at hv
    rw [he] at hv
    simp_rw [norm_quaternion_sub_one_sq] at hv
    rw [←mul_sum] at hv
    linarith only [hv]
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>mul_le_mul_of_nonneg_left (hp p) (hw p))
  have he1 (p : Plaquette 4 n) : w p*((1/2:ℝ)*‖coherentChord U p‖^2)=
      (1/2:ℝ)*(w p*‖coherentChord U p‖^2) := by ring
  have he2 (p : Plaquette 4 n) : w p*((1/16:ℝ)*∑b : PathIndex,potential (coherentLoop U p b))=
      (1/16:ℝ)*(w p*∑b : PathIndex,potential (coherentLoop U p b)) := by ring
  simpa only [he1,he2,←mul_sum,weightedCoherentAction,weightedLoopAction] using h

/-- Exact spatial weighting keeps the leading action coefficient one. -/
theorem weighted_rectangle_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    weightedLoopAction U w+
      (1/4:ℝ)*(∑q,rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i)))^2)+
      weightedTangentDissipation U w≤
      ∑q,rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i))) := by
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex))=>rectangle_tangent_quartic_slack U p b)) (hw p))
  rw [rectanglePull_pairing,rectanglePull_pairing]
  simp only [weightedLoopAction,weightedTangentDissipation,sum_add_distrib,mul_add,←mul_sum] at h ⊢
  have he (z a : ℝ) : z*(4*a)=4*(z*a) := by ring
  simp_rw [he,←mul_sum] at h
  linarith only [h]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration SU2WilsonAveragedLaplace SU2WilsonAveragedBlock

/-- Literal positive weight transport through the actual rectangle stencils. -/
def iteratedRectanglePull (n : ℕ) : (j : ℕ) →
    (Plaquette 4 n → ℝ) → Plaquette 4 (scaleIndex n j) → ℝ
  | 0,w => w
  | j+1,w => rectanglePull (iteratedRectanglePull n j w)

lemma iteratedRectanglePull_nonneg (n j : ℕ) {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    ∀q,0 ≤ iteratedRectanglePull n j w q := by
  induction j with
  | zero => exact hw
  | succ j ih => exact rectanglePull_nonneg ih

lemma iteratedRectanglePull_one (n j : ℕ) :
    iteratedRectanglePull n j (fun _=>(1:ℝ))=fun _=>1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext q
    simp only [iteratedRectanglePull,ih,rectanglePull_one]

lemma iteratedRectanglePull_partition (n j : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1) :
    ∀q,(∑a,iteratedRectanglePull n j (w a) q)=1 := by
  induction j with
  | zero => exact hw
  | succ j ih => exact rectanglePull_partition _ ih

/-- Six plaquettes meet each link in four dimensions. -/
def linkShare {n : ℕ} (w : Plaquette 4 n → ℝ) (l : Link 4 n) : ℝ :=
  (1/6:ℝ)*∑p : Plaquette 4 n,∑i : Fin 4,if linkAt p i=l then w p else 0

lemma linkShare_nonneg {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) (l : Link 4 n) :
    0≤linkShare w l := by
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun p _=>sum_nonneg (fun _ _=>by split_ifs;exact hw p;exact le_rfl))

lemma linkShare_one {n : ℕ} (l : Link 4 n) : linkShare (fun _ : Plaquette 4 n=>(1:ℝ)) l=1 := by
  have h:=sum_linkAt_total (fun e : Link 4 n=>if e=l then (1:ℝ) else 0)
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  unfold linkShare
  nlinarith only [h]

lemma linkShare_partition {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1)
    (l : Link 4 n) : (∑a,linkShare (w a) l)=1 := by
  have h (p : Plaquette 4 n) (i : Fin 4) :
      (∑a : ι,if linkAt p i=l then w a p else 0)=
      (if linkAt p i=l then (1:ℝ) else 0) := by split_ifs <;> simp only [hw,sum_const_zero]
  rw [←linkShare_one l]
  simp only [linkShare,←mul_sum]
  apply congrArg ((1/6:ℝ)*·)
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp_rw [h]

/-- Each actual stochastic gap is charged to the transported spatial weights. -/
def weightedSoftPenalty {n : ℕ} (w : Plaquette 4 n → ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,linkShare w l*softGap V U l

lemma weightedSoftPenalty_nonneg {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (V : Field n) (U : Field (doubleIndex n)) : 0≤weightedSoftPenalty w V U :=
  sum_nonneg (fun l _=>mul_nonneg (linkShare_nonneg hw l) (softGap_nonneg V U l))

lemma weightedSoftPenalty_partition {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1)
    (V : Field n) (U : Field (doubleIndex n)) :
    (∑a,weightedSoftPenalty (w a) V U)=softPenalty V U := by
  unfold weightedSoftPenalty softPenalty
  rw [sum_comm]
  simp only [←sum_mul,linkShare_partition w hw,one_mul]
  rfl

/-- No prior is reset: every mismatch in the actual soft history is retained. -/
def localizedHistoryPenalty (n : ℕ) (w : Plaquette 4 n → ℝ) :
    (j : ℕ) → Field n → History n j → ℝ
  | 0,V,h => weightedSoftPenalty w V h
  | j+1,V,h => weightedSoftPenalty (iteratedRectanglePull n (j+1) w) (finestField n j h.2) h.1+
      localizedHistoryPenalty n w j V h.2

lemma localizedHistoryPenalty_nonneg (n : ℕ) {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    ∀j (V : Field n) (h : History n j),0≤localizedHistoryPenalty n w j V h := by
  intro j
  induction j with
  | zero => intro V h;exact weightedSoftPenalty_nonneg hw V h
  | succ j ih =>
    intro V h
    exact add_nonneg (weightedSoftPenalty_nonneg (iteratedRectanglePull_nonneg n (j+1) hw) _ _) (ih V h.2)

lemma localizedHistoryPenalty_partition (n : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1) :
    ∀j (V : Field n) (h : History n j),
      (∑a,localizedHistoryPenalty n (w a) j V h)=historyPenalty n j (V,h) := by
  intro j
  induction j with
  | zero => intro V h;exact weightedSoftPenalty_partition w hw V h
  | succ j ih =>
    intro V h
    simp only [localizedHistoryPenalty,sum_add_distrib,ih]
    rw [weightedSoftPenalty_partition _ (iteratedRectanglePull_partition n (j+1) w hw)]
    rfl

/-- Actual finest action plus actual local stochastic mismatches. -/
def localizedHistoryAction (n j : ℕ) (α : ℝ) (w : Plaquette 4 n → ℝ)
    (V : Field n) (h : History n j) : ℝ :=
  (∑q : Plaquette 4 (scaleIndex n (j+1)),iteratedRectanglePull n (j+1) w q*
    potential (holonomy (fun i=>finestField n j h (linkAt q i))))+
      α*localizedHistoryPenalty n w j V h

lemma localizedHistoryAction_nonneg (n j : ℕ) {α : ℝ} (hα : 0≤α)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) (V : Field n) (h : History n j) :
    0≤localizedHistoryAction n j α w V h :=
  add_nonneg (sum_nonneg (fun q _=>mul_nonneg (iteratedRectanglePull_nonneg n (j+1) hw q) (potential_bounds _).1))
    (mul_nonneg hα (localizedHistoryPenalty_nonneg n hw j V h))

/-- A literal, depth-independent partition of the original nonlinear history cost. -/
theorem localizedHistoryAction_partition (n j : ℕ) (α : ℝ) {ι : Type*} [Fintype ι]
    (w : ι → Plaquette 4 n → ℝ) (hw : ∀p,(∑a,w a p)=1)
    (V : Field n) (h : History n j) :
    (∑a,localizedHistoryAction n j α (w a) V h)=historyAction n j α (V,h) := by
  unfold localizedHistoryAction
  rw [sum_add_distrib,←mul_sum,localizedHistoryPenalty_partition n w hw]
  rw [sum_comm]
  simp only [←sum_mul,iteratedRectanglePull_partition n (j+1) w hw,one_mul]
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  rfl

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration

lemma cellPoint_base_dist_le {n : ℕ} (x : Site 4 n) (b : PathIndex) (μ ν : Fin 4) :
    dist ((MaxwellAveragedBlock.cellPoint x b,μ) : Link 4 (doubleIndex n)) (doubleSite x,ν)≤1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤1)).mpr
  intro k
  change dist (coordinateCircle (doubleIndex n) (MaxwellAveragedBlock.cellPoint x b k))
    (coordinateCircle (doubleIndex n) (doubleSite x k))≤1
  apply dist_coordinateCircle_le_one (x:=doubleSite x k) _ (Or.inl rfl)
  have hb : (b k).val=0 ∨ (b k).val=1 := by have h:=(b k).isLt;omega
  rcases hb with hb|hb
  · left
    simp only [MaxwellAveragedBlock.cellPoint,Pi.add_apply,MaxwellAveragedBlock.cellOffset,hb,Nat.cast_zero,add_zero]
  · right
    simp only [MaxwellAveragedBlock.cellPoint,Pi.add_apply,MaxwellAveragedBlock.cellOffset,hb,Nat.cast_one]

lemma rectangleSource_coordinate {n : ℕ} (x : Site 4 n) (a : Plane 4) (i : Fin 4) (k : Fin 4) :
    (rectangleSource x a i).1 k=x k ∨ (rectangleSource x a i).1 k=x k+1 := by
  have ha : a.1.1≠a.1.2 := ne_of_lt a.2
  fin_cases i
  · by_cases hk : k=a.1.1 <;> simp [rectangleSource,step,hk]
  · simp [rectangleSource]
  · by_cases hμ : k=a.1.1
    · subst k
      simp [rectangleSource,step,ha]
    · by_cases hν : k=a.1.2 <;> simp [rectangleSource,step,hμ,hν,ha.symm]
  · by_cases hk : k=a.1.2 <;> simp [rectangleSource,step,hk]

lemma rectangleSource_base_dist_le {n : ℕ} (x : Site 4 n) (a : Plane 4) (i : Fin 4) (μ ν : Fin 4) :
    dist (((rectangleSource x a i).1,μ) : Link 4 n) (x,ν)≤1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤1)).mpr
  intro k
  exact dist_coordinateCircle_le_one (rectangleSource_coordinate x a i k) (Or.inl rfl)

lemma rectangleSource_anchor_dist_le {n : ℕ} (p : Plaquette 4 n) (b : PathIndex) (i : Fin 4) :
    dist (((rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i).1,p.2.1.1) : Link 4 (doubleIndex n))
      (blockEdge (p.1,p.2.1.1) 0)≤2 := by
  have h1:=rectangleSource_base_dist_le (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i p.2.1.1 p.2.1.1
  have h2:=cellPoint_base_dist_le p.1 b p.2.1.1 p.2.1.1
  have h2' : dist (MaxwellAveragedBlock.cellPoint p.1 b,p.2.1.1) (blockEdge (p.1,p.2.1.1) 0)≤1 := by
    simpa only [blockEdge_zero] using h2
  exact (dist_triangle _ (MaxwellAveragedBlock.cellPoint p.1 b,p.2.1.1) _).trans (by linarith only [h1,h2'])

lemma rectanglePull_pos_parent {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (q : Plaquette 4 (doubleIndex n)) (hq : 0<rectanglePull w q) :
    ∃p b i,0<w p ∧ rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q := by
  have ht (p : Plaquette 4 n) (b : PathIndex) (i : Fin 4) :
      0≤(if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w p else 0) := by
    split_ifs;exact hw p;exact le_rfl
  have hs : 0<(∑p : Plaquette 4 n,∑b : PathIndex,∑i : Fin 4,
      if rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i=q then w p else 0) := by
    unfold rectanglePull at hq
    linarith only [hq]
  obtain ⟨p,_,hp⟩ := (sum_pos_iff_of_nonneg (fun p _=>sum_nonneg (fun b _=>sum_nonneg (fun i _=>ht p b i)))).mp hs
  obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun b _=>sum_nonneg (fun i _=>ht p b i))).mp hp
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun i _=>ht p b i)).mp hb
  split_ifs at hi with he
  · exact ⟨p,b,i,hi,he⟩
  · exact (lt_irrefl _ hi).elim

/-- Rooted weights form an exact spatial partition. -/
def rootWeight {n : ℕ} (p q : Plaquette 4 n) : ℝ := if q=p then 1 else 0

lemma rootWeight_nonneg {n : ℕ} (p q : Plaquette 4 n) : 0≤rootWeight p q := by
  unfold rootWeight
  split_ifs <;> norm_num

lemma rootWeight_partition {n : ℕ} (q : Plaquette 4 n) :
    (∑p : Plaquette 4 n,rootWeight p q)=1 := by simp [rootWeight]

/-- Fine action assigned to a coarse plaquette lies in a fixed physical cone. -/
theorem iterated_root_support_dist (n : ℕ) (p : Plaquette 4 n) :
    ∀j (q : Plaquette 4 (scaleIndex n j)),0 < iteratedRectanglePull n j (rootWeight p) q →
      dist ((q.1,q.2.1.1) : Link 4 (scaleIndex n j)) (scaleAnchor j (p.1,p.2.1.1))≤
        2*((2:ℝ)^j-1) := by
  intro j
  induction j with
  | zero =>
    intro q hq
    by_cases he : q=p
    · subst q
      simp [scaleAnchor]
    · simp [iteratedRectanglePull,rootWeight,he] at hq
  | succ j ih =>
    intro q hq
    obtain ⟨r,b,i,hr,he⟩:=rectanglePull_pos_parent
      (iteratedRectanglePull_nonneg n j (rootWeight_nonneg p)) q hq
    have hnear:=rectangleSource_anchor_dist_le r b i
    have hplane : q.2=r.2 := by
      rw [←he]
      fin_cases i <;> rfl
    have hdist : dist ((q.1,q.2.1.1) : Link 4 (scaleIndex n (j+1)))
        (blockEdge (r.1,r.2.1.1) 0)≤2 := by
      rw [he] at hnear
      simpa only [hplane] using hnear
    have hold:=ih r hr
    have hscaled:=mul_le_mul_of_nonneg_left hold (by norm_num : (0:ℝ)≤2)
    rw [←dist_blockEdge_zero] at hscaled
    change dist ((q.1,q.2.1.1) : Link 4 (scaleIndex n (j+1)))
      (blockEdge (scaleAnchor j (p.1,p.2.1.1)) 0)≤_
    calc
      _≤dist ((q.1,q.2.1.1) : Link 4 (scaleIndex n (j+1))) (blockEdge (r.1,r.2.1.1) 0)+
          dist (blockEdge (r.1,r.2.1.1) 0) (blockEdge (scaleAnchor j (p.1,p.2.1.1)) 0) := dist_triangle _ _ _
      _≤2+2*(2*((2:ℝ)^j-1)) := add_le_add hdist hscaled
      _=_ := by rw [pow_succ];ring


/-- The actual coherent mean inherits the same weighted reserve. -/
theorem weighted_coherent_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    weightedCoherentAction U w+
      (1/4:ℝ)*(∑q,rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i)))^2)+
      weightedTangentDissipation U w≤
      ∑q,rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i))) := by
  have h1:=weightedCoherentAction_le_loop U hw
  have h2:=weighted_rectangle_reserve U hw
  linarith only [h1,h2]

/-- The action-support radius is bounded in the original lattice units. -/
theorem iterated_root_support_physical_dist (n j : ℕ) (p : Plaquette 4 n)
    (q : Plaquette 4 (scaleIndex n j)) (hq : 0 < iteratedRectanglePull n j (rootWeight p) q) :
    dist ((q.1,q.2.1.1) : Link 4 (scaleIndex n j)) (scaleAnchor j (p.1,p.2.1.1))/(2:ℝ)^j<2 := by
  have h:=iterated_root_support_dist n p j q hq
  apply (div_lt_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) j)).mpr
  linarith only [h]

/-- Rooted local costs sum to the actual unmodified nonlinear history cost. -/
theorem rooted_history_cost_partition (n j : ℕ) (α : ℝ)
    (V : SU2WilsonAveragedBlock.Field n) (h : SU2WilsonAveragedLaplace.History n j) :
    (∑p : Plaquette 4 n,localizedHistoryAction n j α (rootWeight p) V h)=
      SU2WilsonAveragedLaplace.historyAction n j α (V,h) :=
  localizedHistoryAction_partition n j α rootWeight rootWeight_partition V h

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonBlockGauge

def pathStraightLink {n : ℕ} (l : Link 4 n) (b : PathIndex) (i : Fin 2) : Link 4 (doubleIndex n) :=
  if i=0 then (MaxwellAveragedBlock.cellPoint l.1 b,l.2)
  else (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)

def pathLinkPull {n : ℕ} (a : Link 4 n → ℝ) (e : Link 4 (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,∑b : PathIndex,∑i : Fin 2,if pathStraightLink l b i=e then a l else 0

lemma pathLinkPull_pairing {n : ℕ} (a : Link 4 n → ℝ) (v : Link 4 (doubleIndex n) → ℝ) :
    (∑e,pathLinkPull a e*v e)=∑l : Link 4 n,∑b : PathIndex,
      a l*(v (MaxwellAveragedBlock.cellPoint l.1 b,l.2)+v (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)) := by
  have h:=sum_fiber_mul
    (fun t : (Link 4 n×PathIndex)×Fin 2=>pathStraightLink t.1.1 t.1.2 t.2)
    (fun t=>a t.1.1) v
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,pathStraightLink,ite_true,
    show (1 : Fin 2)≠0 from by decide,ite_false,←mul_add] at h
  simpa only [pathLinkPull,Fintype.sum_prod_type,Fin.sum_univ_two,pathStraightLink,ite_true,
    show (1 : Fin 2)≠0 from by decide,ite_false,←mul_add] using h

lemma sum_pathStraight_links {n : ℕ} (v : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑b : PathIndex,
      (v (MaxwellAveragedBlock.cellPoint l.1 b,l.2)+v (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)))=
      2*∑e,v e := by
  have hfirst : (∑l : Link 4 n,∑b : PathIndex,v (MaxwellAveragedBlock.cellPoint l.1 b,l.2))=∑e,v e := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z=>v (z,μ))
  have hsecond : (∑l : Link 4 n,∑b : PathIndex,v (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))=∑e,v e := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells_shift (fun z=>v (z,μ)) (step μ)
  simp only [sum_add_distrib]
  rw [hfirst,hsecond]
  ring

lemma pathLinkPull_one {n : ℕ} (e : Link 4 (doubleIndex n)) :
    pathLinkPull (fun _ : Link 4 n=>(1:ℝ)) e=2 := by
  have h:=sum_pathStraight_links (fun f : Link 4 (doubleIndex n)=>if f=e then (1:ℝ) else 0)
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  unfold pathLinkPull
  simp only [Fin.sum_univ_two,pathStraightLink,ite_true,show (1 : Fin 2)≠0 from by decide,ite_false]
  simpa only [mul_one] using h

lemma pathLinkPull_nonneg {n : ℕ} {a : Link 4 n → ℝ} (ha : ∀l,0≤a l)
    (e : Link 4 (doubleIndex n)) : 0≤pathLinkPull a e :=
  sum_nonneg (fun l _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split_ifs;exact ha l;exact le_rfl)))

lemma pathLinkPull_mono {n : ℕ} {a b : Link 4 n → ℝ} (h : ∀l,a l≤b l)
    (e : Link 4 (doubleIndex n)) : pathLinkPull a e≤pathLinkPull b e := by
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro i _
  split_ifs
  · exact h l
  · rfl

lemma pathLinkPull_const {n : ℕ} (c : ℝ) (e : Link 4 (doubleIndex n)) :
    pathLinkPull (fun _ : Link 4 n=>c) e=2*c := by
  have he (l : Link 4 n) (b : PathIndex) (i : Fin 2) :
      (if pathStraightLink l b i=e then c else 0)=
      c*(if pathStraightLink l b i=e then (1:ℝ) else 0) := by split_ifs <;> ring
  unfold pathLinkPull
  simp_rw [he,←mul_sum]
  have h:=pathLinkPull_one e
  unfold pathLinkPull at h
  rw [h]
  ring

lemma pathLinkPull_le {n : ℕ} {a : Link 4 n → ℝ} {c : ℝ} (ha : ∀l,a l≤c)
    (e : Link 4 (doubleIndex n)) : pathLinkPull a e≤2*c := by
  simpa only [pathLinkPull_const] using pathLinkPull_mono ha e

def neighborhoodPull {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ)
    (q : Plaquette 4 (doubleIndex n)) : ℝ :=
  ∑e : Link 4 (doubleIndex n),if q∈linkNeighborhood e then a e else 0

lemma neighborhoodPull_pairing {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ)
    (v : Plaquette 4 (doubleIndex n) → ℝ) :
    (∑q,neighborhoodPull a q*v q)=∑e : Link 4 (doubleIndex n),a e*∑q∈linkNeighborhood e,v q := by
  simp only [neighborhoodPull,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←sum_filter]
  have he : (univ.filter (fun q : Plaquette 4 (doubleIndex n)=>q∈linkNeighborhood e))=linkNeighborhood e := by ext q;simp
  rw [he,←mul_sum]

lemma neighborhoodPull_nonneg {n : ℕ} {a : Link 4 (doubleIndex n) → ℝ} (ha : ∀e,0≤a e)
    (q : Plaquette 4 (doubleIndex n)) : 0≤neighborhoodPull a q :=
  sum_nonneg (fun e _=>by split_ifs;exact ha e;exact le_rfl)

lemma neighborhoodPull_one_le {n : ℕ} (q : Plaquette 4 (doubleIndex n)) :
    neighborhoodPull (fun _ : Link 4 (doubleIndex n)=>(1:ℝ)) q≤512 := by
  have h:=sum_linkNeighborhood_le (fun p : Plaquette 4 (doubleIndex n)=>if p=q then (1:ℝ) else 0)
    (fun _=>by split_ifs <;> norm_num)
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  simpa only [neighborhoodPull,mul_one] using h

lemma neighborhoodPull_mono {n : ℕ} {a b : Link 4 (doubleIndex n) → ℝ} (h : ∀e,a e≤b e)
    (q : Plaquette 4 (doubleIndex n)) : neighborhoodPull a q≤neighborhoodPull b q := by
  apply sum_le_sum
  intro e _
  split_ifs
  · exact h e
  · rfl

lemma neighborhoodPull_const {n : ℕ} (c : ℝ) (q : Plaquette 4 (doubleIndex n)) :
    neighborhoodPull (fun _ : Link 4 (doubleIndex n)=>c) q=
      c*neighborhoodPull (fun _ : Link 4 (doubleIndex n)=>(1:ℝ)) q := by
  unfold neighborhoodPull
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

lemma neighborhoodPull_le {n : ℕ} {a : Link 4 (doubleIndex n) → ℝ} {c : ℝ}
    (hc : 0≤c) (ha : ∀e,a e≤c) (q : Plaquette 4 (doubleIndex n)) : neighborhoodPull a q≤512*c := by
  have h:=neighborhoodPull_mono ha q
  rw [neighborhoodPull_const] at h
  have h1:=mul_le_mul_of_nonneg_left (neighborhoodPull_one_le q) hc
  linarith only [h,h1]

lemma linkShare_mono {n : ℕ} {a b : Plaquette 4 n → ℝ} (h : ∀p,a p≤b p)
    (l : Link 4 n) : linkShare a l≤linkShare b l := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro i _
  split_ifs
  · exact h p
  · rfl

lemma linkShare_le_one {n : ℕ} {a : Plaquette 4 n → ℝ} (h : ∀p,a p≤1)
    (l : Link 4 n) : linkShare a l≤1 := by
  simpa only [linkShare_one] using linkShare_mono h l

def polarCubicPull {n : ℕ} (w : Plaquette 4 n → ℝ) (q : Plaquette 4 (doubleIndex n)) : ℝ :=
  4096*rectanglePull w q+603979776*neighborhoodPull (pathLinkPull (linkShare w)) q

lemma polarCubicPull_nonneg {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (q : Plaquette 4 (doubleIndex n)) : 0≤polarCubicPull w q := by
  exact add_nonneg (mul_nonneg (by norm_num) (rectanglePull_nonneg hw q))
    (mul_nonneg (by norm_num) (neighborhoodPull_nonneg (pathLinkPull_nonneg (linkShare_nonneg hw)) q))

lemma polarCubicPull_le {n : ℕ} {w : Plaquette 4 n → ℝ}
    (hw0 : ∀p,0≤w p) (hw1 : ∀p,w p≤1) (q : Plaquette 4 (doubleIndex n)) :
    polarCubicPull w q≤1099511627776 := by
  have hr:=(rectanglePull_bounds hw0 hw1 q).2
  have hpath (e : Link 4 (doubleIndex n)) : pathLinkPull (linkShare w) e≤2 := by
    simpa only [mul_one] using pathLinkPull_le (linkShare_le_one hw1) e
  have hp:=neighborhoodPull_le (by norm_num : (0:ℝ)≤2) hpath q
  unfold polarCubicPull
  linarith only [hr,hp]

lemma linkShare_pairing {n : ℕ} (w : Plaquette 4 n → ℝ) (v : Link 4 n → ℝ) :
    (∑l,linkShare w l*v l)=(1/6:ℝ)*∑p : Plaquette 4 n,w p*∑i : Fin 4,v (linkAt p i) := by
  have h:=sum_fiber_mul (fun t : Plaquette 4 n×Fin 4=>linkAt t.1 t.2) (fun t=>w t.1) v
  have h' : (∑l : Link 4 n,(∑p : Plaquette 4 n,∑i : Fin 4,if linkAt p i=l then w p else 0)*v l)=
      ∑p : Plaquette 4 n,∑i : Fin 4,w p*v (linkAt p i) := by
    simpa only [Fintype.sum_prod_type] using h
  calc
    _=(1/6:ℝ)*(∑l : Link 4 n,(∑p : Plaquette 4 n,∑i : Fin 4,if linkAt p i=l then w p else 0)*v l) := by
      simp only [linkShare,mul_assoc,←mul_sum]
    _=(1/6:ℝ)*(∑p : Plaquette 4 n,∑i : Fin 4,w p*v (linkAt p i)) := congrArg ((1/6:ℝ)*·) h'
    _=_ := by simp only [←mul_sum]

lemma weighted_sum_mul_bound {ι : Type*} [Fintype ι] (a f g : ι → ℝ) (c : ℝ)
    (ha : ∀i,0≤a i) (h : ∀i,f i≤c*g i) :
    (∑i,a i*f i)≤c*∑i,a i*g i := by
  calc
    _≤∑i,a i*(c*g i) := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (ha i))
    _=∑i,c*(a i*g i) := sum_congr rfl (fun _ _=>by ring)
    _=_ := (mul_sum _ _ _).symm

lemma step_base_dist_le {n : ℕ} (x : Site 4 n) (a μ ν : Fin 4) :
    dist ((x+step a,μ) : Link 4 n) (x,ν)≤1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤1)).mpr
  intro k
  apply dist_coordinateCircle_le_one (x:=x k) _ (Or.inl rfl)
  by_cases hk : k=a
  · right;simp [step,hk]
  · left;simp [step,hk]

lemma plaquette_anchor_link_dist_le {n : ℕ} (p : Plaquette 4 n) (i : Fin 4) :
    dist (blockEdge (linkAt p i) 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤2 := by
  have h : dist (linkAt p i) (linkAt p 0)≤1 :=
    (Mettapedia.Combinatorics.PolymerGas.dist_le_polymerDiam
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (mem_image.mpr ⟨0,mem_univ _,rfl⟩)).trans (diam_support_le p)
  have hs:=mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
  rw [←dist_blockEdge_zero] at hs
  have hd : dist (blockEdge (linkAt p i) 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))=
      dist (blockEdge (linkAt p i) 0) (blockEdge (linkAt p 0) 0) := by
    simp only [blockEdge_zero]
    rfl
  rw [hd]
  simpa only [mul_one] using hs

lemma cell_path_link_dist_le {n : ℕ} (p : Plaquette 4 n) (i : Fin 4) (b : PathIndex) :
    dist ((MaxwellAveragedBlock.cellPoint (linkAt p i).1 b,(linkAt p i).2) : Link 4 (doubleIndex n))
      (doubleSite p.1,0)≤3 := by
  have h1:=cellPoint_base_dist_le (linkAt p i).1 b (linkAt p i).2 (linkAt p i).2
  have h2:=plaquette_anchor_link_dist_le p i
  have h1' : dist ((MaxwellAveragedBlock.cellPoint (linkAt p i).1 b,(linkAt p i).2) : Link 4 (doubleIndex n))
      (blockEdge (linkAt p i) 0)≤1 := by simpa only [blockEdge_zero] using h1
  exact (dist_triangle _ (blockEdge (linkAt p i) 0) _).trans (by linarith only [h1',h2])

lemma cell_next_path_link_dist_le {n : ℕ} (p : Plaquette 4 n) (i : Fin 4) (b : PathIndex) :
    dist ((MaxwellAveragedBlock.cellPoint (linkAt p i).1 b+step (linkAt p i).2,(linkAt p i).2) : Link 4 (doubleIndex n))
      (doubleSite p.1,0)≤4 := by
  have h1:=step_base_dist_le (MaxwellAveragedBlock.cellPoint (linkAt p i).1 b)
    (linkAt p i).2 (linkAt p i).2 (linkAt p i).2
  have h2:=cell_path_link_dist_le p i b
  exact (dist_triangle _ (MaxwellAveragedBlock.cellPoint (linkAt p i).1 b,(linkAt p i).2) _).trans
    (by linarith only [h1,h2])

lemma linkShare_pos_parent {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (l : Link 4 n) (hl : 0<linkShare w l) : ∃p i,0<w p ∧ linkAt p i=l := by
  have ht (p : Plaquette 4 n) (i : Fin 4) : 0≤(if linkAt p i=l then w p else 0) := by
    split_ifs;exact hw p;exact le_rfl
  have hs : 0<(∑p : Plaquette 4 n,∑i : Fin 4,if linkAt p i=l then w p else 0) := by
    unfold linkShare at hl
    linarith only [hl]
  obtain ⟨p,_,hp⟩:=(sum_pos_iff_of_nonneg (fun p _=>sum_nonneg (fun i _=>ht p i))).mp hs
  obtain ⟨i,_,hi⟩:=(sum_pos_iff_of_nonneg (fun i _=>ht p i)).mp hp
  split_ifs at hi with he
  · exact ⟨p,i,hi,he⟩
  · exact (lt_irrefl _ hi).elim

lemma pathLinkPull_pos_parent {n : ℕ} {a : Link 4 n → ℝ} (ha : ∀l,0≤a l)
    (e : Link 4 (doubleIndex n)) (he : 0<pathLinkPull a e) :
    ∃l b i,0<a l ∧ pathStraightLink l b i=e := by
  have ht (l : Link 4 n) (b : PathIndex) (i : Fin 2) :
      0≤(if pathStraightLink l b i=e then a l else 0) := by
    split_ifs;exact ha l;exact le_rfl
  obtain ⟨l,_,hl⟩:=(sum_pos_iff_of_nonneg (fun l _=>sum_nonneg (fun b _=>sum_nonneg (fun i _=>ht l b i)))).mp he
  obtain ⟨b,_,hb⟩:=(sum_pos_iff_of_nonneg (fun b _=>sum_nonneg (fun i _=>ht l b i))).mp hl
  obtain ⟨i,_,hi⟩:=(sum_pos_iff_of_nonneg (fun i _=>ht l b i)).mp hb
  split_ifs at hi with hh
  · exact ⟨l,b,i,hi,hh⟩
  · exact (lt_irrefl _ hi).elim

lemma neighborhoodPull_pos_parent {n : ℕ} {a : Link 4 (doubleIndex n) → ℝ} (ha : ∀e,0≤a e)
    (q : Plaquette 4 (doubleIndex n)) (hq : 0<neighborhoodPull a q) :
    ∃e,0<a e ∧ q∈linkNeighborhood e := by
  obtain ⟨e,_,he⟩:=(sum_pos_iff_of_nonneg (fun e _=>by split_ifs;exact ha e;exact le_rfl)).mp hq
  split_ifs at he with hh
  · exact ⟨e,he,hh⟩
  · exact (lt_irrefl _ he).elim

lemma pathStraightLink_near_plaquette {n : ℕ} (p : Plaquette 4 n) (i : Fin 4)
    (b : PathIndex) (j : Fin 2) :
    dist (pathStraightLink (linkAt p i) b j) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤4 := by
  fin_cases j
  · exact (cell_path_link_dist_le p i b).trans (by norm_num)
  · exact cell_next_path_link_dist_le p i b

theorem polarCubicPull_locality {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (q : Plaquette 4 (doubleIndex n)) (hq : 0<polarCubicPull w q) :
    ∃p : Plaquette 4 n,0<w p ∧ dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤6 := by
  by_cases hr : 0<rectanglePull w q
  · obtain ⟨p,b,i,hp,he⟩:=rectanglePull_pos_parent hw q hr
    refine ⟨p,hp,?_⟩
    have hn:=rectangleSource_anchor_dist_le p b i
    have hd : dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))=
      dist (((rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i).1,p.2.1.1) : Link 4 (doubleIndex n))
        (blockEdge (p.1,p.2.1.1) 0) := by
      rw [←he]
      simp only [blockEdge_zero]
      rfl
    rw [hd]
    exact hn.trans (by norm_num)
  · have hn : 0<neighborhoodPull (pathLinkPull (linkShare w)) q := by
      unfold polarCubicPull at hq
      have hr0 : rectanglePull w q≤0 := le_of_not_gt hr
      by_contra h
      have hh : neighborhoodPull (pathLinkPull (linkShare w)) q≤0 := le_of_not_gt h
      linarith only [hq,hr0,hh]
    obtain ⟨e,he,hqe⟩:=neighborhoodPull_pos_parent (pathLinkPull_nonneg (linkShare_nonneg hw)) q hn
    obtain ⟨l,b,j,hl,hel⟩:=pathLinkPull_pos_parent (linkShare_nonneg hw) e he
    obtain ⟨p,i,hp,hli⟩:=linkShare_pos_parent hw l hl
    refine ⟨p,hp,?_⟩
    have h1:=linkNeighborhood_radius e q hqe
    have h2:=pathStraightLink_near_plaquette p i b j
    rw [hli,hel] at h2
    have h:=dist_triangle (linkAt q 0) e ((doubleSite p.1,0) : Link 4 (doubleIndex n))
    rw [dist_comm (linkAt q 0) e] at h
    linarith only [h,h1,h2]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
