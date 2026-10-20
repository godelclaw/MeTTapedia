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
