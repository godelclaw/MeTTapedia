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

Both ordered rectangle orientations pay the full in-plane covariant
curvature energy. Actual weighted Wilson force is controlled by this
coherent reserve, retaining the exact shifted-weight excess. Its contacts
are bounded by literal local two-endpoint Wilson action. No small-field
premise or replacement of the stochastic law enters these reserve identities.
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


namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry
lemma ite_zero_add (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then a+b else 0)=(if P then a else 0)+(if P then b else 0) := by split_ifs <;> ring
lemma ite_zero_smul (P : Prop) [Decidable P] (c a : ℝ) :
    (if P then c*a else 0)=c*(if P then a else 0) := by split_ifs <;> ring

lemma rectanglePull_smul {n : ℕ} (c : ℝ) (w : Plaquette 4 n → ℝ) :
    rectanglePull (fun p=>c*w p)=fun q=>c*rectanglePull w q := by
  funext q
  simp only [rectanglePull,ite_zero_smul,←mul_sum]
  ring

lemma linkShare_add {n : ℕ} (w v : Plaquette 4 n → ℝ) :
    linkShare (fun p=>w p+v p)=fun l=>linkShare w l+linkShare v l := by
  funext l
  simp only [linkShare,ite_zero_add,sum_add_distrib,mul_add]

lemma linkShare_smul {n : ℕ} (c : ℝ) (w : Plaquette 4 n → ℝ) :
    linkShare (fun p=>c*w p)=fun l=>c*linkShare w l := by
  funext l
  simp only [linkShare,ite_zero_smul,←mul_sum]
  ring

lemma pathLinkPull_add {n : ℕ} (a b : Link 4 n → ℝ) :
    pathLinkPull (fun l=>a l+b l)=fun e=>pathLinkPull a e+pathLinkPull b e := by
  funext e
  simp only [pathLinkPull,ite_zero_add,sum_add_distrib]

lemma pathLinkPull_smul {n : ℕ} (c : ℝ) (a : Link 4 n → ℝ) :
    pathLinkPull (fun l=>c*a l)=fun e=>c*pathLinkPull a e := by
  funext e
  simp only [pathLinkPull,ite_zero_smul,←mul_sum]

lemma neighborhoodPull_add {n : ℕ} (a b : Link 4 (doubleIndex n) → ℝ) :
    neighborhoodPull (fun l=>a l+b l)=fun q=>neighborhoodPull a q+neighborhoodPull b q := by
  funext q
  simp only [neighborhoodPull,ite_zero_add,sum_add_distrib]

lemma neighborhoodPull_smul {n : ℕ} (c : ℝ) (a : Link 4 (doubleIndex n) → ℝ) :
    neighborhoodPull (fun l=>c*a l)=fun q=>c*neighborhoodPull a q := by
  funext q
  simp only [neighborhoodPull,ite_zero_smul,←mul_sum]

lemma polarCubicPull_add {n : ℕ} (w v : Plaquette 4 n → ℝ) :
    polarCubicPull (fun p=>w p+v p)=fun q=>polarCubicPull w q+polarCubicPull v q := by
  funext q
  simp only [polarCubicPull,rectanglePull_add,linkShare_add,pathLinkPull_add,neighborhoodPull_add]
  ring

lemma polarCubicPull_smul {n : ℕ} (c : ℝ) (w : Plaquette 4 n → ℝ) :
    polarCubicPull (fun p=>c*w p)=fun q=>c*polarCubicPull w q := by
  funext q
  simp only [polarCubicPull,rectanglePull_smul,linkShare_smul,pathLinkPull_smul,neighborhoodPull_smul]
  ring

lemma polarCubicPull_mono {n : ℕ} {w v : Plaquette 4 n → ℝ} (h : ∀p,w p≤v p)
    (q : Plaquette 4 (doubleIndex n)) : polarCubicPull w q≤polarCubicPull v q := by
  have h1:=rectanglePull_mono h q
  have h2:=neighborhoodPull_mono (pathLinkPull_mono (linkShare_mono h)) q
  unfold polarCubicPull
  linarith only [h1,h2]

/-- Only input weights within the actual stencil need a pointwise bound. -/
lemma polarCubicPull_local_bound {n : ℕ} {w : Plaquette 4 n → ℝ}
    (q : Plaquette 4 (doubleIndex n)) {c : ℝ} (hc : 0≤c)
    (hlocal : ∀p : Plaquette 4 n,
      dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤6 → w p≤c) :
    polarCubicPull w q≤1099511627776*c := by
  let v : Plaquette 4 n → ℝ:=fun p=>max 0 (w p-c)
  have hv : ∀p,0≤v p := fun _=>le_max_left _ _
  have hz : polarCubicPull v q=0 := by
    apply le_antisymm _ (polarCubicPull_nonneg hv q)
    by_contra hn
    have hp : 0<polarCubicPull v q := lt_of_not_ge hn
    obtain ⟨p,hp,hd⟩:=polarCubicPull_locality hv q hp
    have he : v p=0 := max_eq_left (sub_nonpos.mpr (hlocal p hd))
    rw [he] at hp
    exact (lt_irrefl _ hp).elim
  have hm:=polarCubicPull_mono (w:=w) (v:=fun p=>c+v p)
    (fun p=>by have h:=le_max_right (0:ℝ) (w p-c);change w p≤c+max 0 (w p-c);linarith only [h]) q
  have he : (fun _ : Plaquette 4 n=>c)=(fun _ : Plaquette 4 n=>c*1) := by funext _;ring
  simp only [polarCubicPull_add,hz,add_zero] at hm
  rw [he,polarCubicPull_smul] at hm
  have hb:=mul_le_mul_of_nonneg_left (polarCubicPull_le (w:=fun _=>(1:ℝ))
    (fun _=>by norm_num) (fun _=>le_rfl) q) hc
  nlinarith only [hm,hb]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration

lemma sum_faceSitesAlong_swap {n : ℕ} (f : Site 4 n → ℝ) (x : Site 4 n) (μ ν : Fin 4) :
    (∑i : Fin 4,f (faceSitesAlong x ν μ i))=∑i : Fin 4,f (faceSitesAlong x μ ν i) := by
  simp only [Fin.sum_univ_four,faceSitesAlong,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply]
  have he : x+step ν+step μ=x+step μ+step ν := by abel
  rw [he]
  ring

lemma rectangle_tangent_both_weighted_point {n : ℕ} (U : Link 4 n → SU2)
    (x : Site 4 n) (μ ν : Fin 4) :
    potential (rectangleAlong U x μ ν)+
      (∑i : Fin 4,potential (faceAlong U (faceSitesAlong x μ ν i) μ ν)^2)+
      (1/2:ℝ)*(‖covariantCurvatureDifference U x μ ν μ‖^2+
        ‖covariantCurvatureDifference U x μ ν ν‖^2)≤
      4*∑i : Fin 4,potential (faceAlong U (faceSitesAlong x μ ν i) μ ν) := by
  have hμ:=rectangle_tangent_along U x μ ν
  have hν:=rectangle_tangent_along U x ν μ
  have hf (y : Site 4 n) : potential (faceAlong U y ν μ)=potential (faceAlong U y μ ν) := by
    rw [faceAlong_swap U y μ ν,WilsonBianchi.potential_inverse]
  rw [rectangleAlong_swap,WilsonBianchi.potential_inverse] at hν
  simp_rw [hf,covariantCurvatureDifference_swap_norm U _ μ ν ν,
    sum_faceSitesAlong_swap (fun y=>potential (faceAlong U y μ ν)^2) x μ ν,
    sum_faceSitesAlong_swap (fun y=>potential (faceAlong U y μ ν)) x μ ν] at hν
  nlinarith only [hμ,hν,sq_nonneg ‖covariantCurvatureDifference U (x+step ν) μ ν μ‖,
    sq_nonneg ‖covariantCurvatureDifference U (x+step μ) ν μ ν‖]

/-- The actual covariant derivatives at the starting vertex of every translated rectangle. -/
def cellCurvatureEnergy {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : ℝ :=
  ∑p : Plaquette 4 n,∑b : PathIndex,w p*
    (‖covariantCurvatureDifference U (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2 p.2.1.1‖^2+
      ‖covariantCurvatureDifference U (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2 p.2.1.2‖^2)

lemma cellCurvatureEnergy_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) : 0≤cellCurvatureEnergy U w :=
  sum_nonneg (fun p _=>sum_nonneg (fun _ _=>mul_nonneg (hw p) (by positivity)))

lemma faceSitesAlong_eq_rectangleSource {n : ℕ} (x : Site 4 n) (a : Plane 4) (i : Fin 4) :
    (faceSitesAlong x a.1.1 a.1.2 i,a)=rectangleSource x a i := by
  fin_cases i <;> rfl

lemma rectangle_weighted_both_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    weightedLoopAction U w+(1/4:ℝ)*
      (∑q : Plaquette 4 (doubleIndex n),rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i)))^2)+
      (1/32:ℝ)*cellCurvatureEnergy U w≤
      ∑q : Plaquette 4 (doubleIndex n),rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i))) := by
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex))=>
      mul_le_mul_of_nonneg_left (rectangle_tangent_both_weighted_point U
        (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2) (hw p)))
  have hf (p : Plaquette 4 n) (b : PathIndex) (i : Fin 4) :
      potential (faceAlong U (faceSitesAlong (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2 i) p.2.1.1 p.2.1.2)=
      potential (holonomy (fun k=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) k))) := by
    have he:=congrArg SU2WilsonBlockIntegration.potential
      (faceAlong_eq_holonomy (n:=doubleIndex n) U
        (faceSitesAlong (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2 i,p.2))
    simpa only [faceSitesAlong_eq_rectangleSource] using he
  have hr (p : Plaquette 4 n) (b : PathIndex) :
      potential (rectangleAlong U (MaxwellAveragedBlock.cellPoint p.1 b) p.2.1.1 p.2.1.2)=potential (coherentLoop U p b) := by
    rw [coherentLoop_eq_rectangle,WilsonBianchi.potential_conjugate]
    rfl
  simp_rw [hf,hr] at h
  rw [rectanglePull_pairing,rectanglePull_pairing]
  simp only [weightedLoopAction,cellCurvatureEnergy,mul_add,sum_add_distrib,←mul_sum] at h ⊢
  have hfour (z v : ℝ) : z*(4*v)=4*(z*v) := by ring
  have hhalf (z v : ℝ) : z*((1/2)*v)=(1/2)*(z*v) := by ring
  simp_rw [hfour,hhalf,←mul_sum] at h
  linarith only [h]

lemma coherent_weighted_both_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    weightedCoherentAction U w+(1/4:ℝ)*
      (∑q : Plaquette 4 (doubleIndex n),rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i)))^2)+
      (1/32:ℝ)*cellCurvatureEnergy U w≤
      ∑q : Plaquette 4 (doubleIndex n),rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i))) := by
  have h1:=rectangle_weighted_both_reserve U hw
  have h2:=weightedCoherentAction_le_loop U hw
  linarith only [h1,h2]

/-- The literal coarse-cell weight at a fine plaquette, without changing its plane. -/
def cellLiftWeight {n : ℕ} (w : Plaquette 4 n → ℝ)
    (p : Plaquette 4 (doubleIndex n)) : ℝ :=
  w (((MaxwellAveragedBlock.cellEquiv 4 n).symm p.1).1,p.2)

lemma cellLiftWeight_cellPoint {n : ℕ} (w : Plaquette 4 n → ℝ) (p : Plaquette 4 n) (b : PathIndex) :
    cellLiftWeight w (MaxwellAveragedBlock.cellPoint p.1 b,p.2)=w p := by
  change w (((MaxwellAveragedBlock.cellEquiv 4 n).symm
    ((MaxwellAveragedBlock.cellEquiv 4 n) (p.1,b))).1,p.2)=w p
  rw [Equiv.symm_apply_apply]

lemma cellLiftWeight_nonneg {n : ℕ} {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    (p : Plaquette 4 (doubleIndex n)) : 0≤cellLiftWeight w p := hw _

lemma cellLiftWeight_pairing {n : ℕ} (w : Plaquette 4 n → ℝ)
    (f : Plaquette 4 (doubleIndex n) → ℝ) :
    (∑p : Plaquette 4 (doubleIndex n),cellLiftWeight w p*f p)=
      ∑p : Plaquette 4 n,∑b : PathIndex,w p*f (MaxwellAveragedBlock.cellPoint p.1 b,p.2) := by
  rw [←sum_cells_plaquettes (fun p=>cellLiftWeight w p*f p)]
  simp_rw [cellLiftWeight_cellPoint]

lemma cellCurvatureEnergy_eq {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : cellCurvatureEnergy U w=
    ∑p : Plaquette 4 (doubleIndex n),cellLiftWeight w p*
      (‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖^2+
        ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖^2) := by
  unfold cellCurvatureEnergy
  rw [cellLiftWeight_pairing]

/-- Fine action response under the explicit site weight. -/
def weightedForceEnergy {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ) : ℝ :=
  ∑l : Link 4 n,v l.1*‖wilsonForce U l‖^2

/-- The two actual forward-curvature weights induced by the backward Wilson force. -/
def shiftedCurvatureEnergy {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ) : ℝ :=
  ∑p : Plaquette 4 n,
    (v (p.1+step p.2.1.1)*‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖^2+
      v (p.1+step p.2.1.2)*‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖^2)

lemma weighted_backwardCurvatureDifference_eq {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ) :
    (∑l : Link 4 n,v l.1*∑ν∈univ.erase l.2,‖backwardCurvatureDifference U l.1 l.2 ν ν‖^2)=
      shiftedCurvatureEnergy U v := by
  simp_rw [backwardCurvatureDifference_norm_sq]
  rw [Fintype.sum_prod_type]
  have h:=sum_ordered_plane (fun μ ν=>∑x : Site 4 n,
    v x*‖covariantCurvatureDifference U (x-step ν) μ ν ν‖^2)
  have ht (μ ν : Fin 4) :
      (∑x : Site 4 n,v x*‖covariantCurvatureDifference U (x-step ν) μ ν ν‖^2)=
      ∑x : Site 4 n,v (x+step ν)*‖covariantCurvatureDifference U x μ ν ν‖^2 := by
    have he:=Equiv.sum_comp (Equiv.addRight (step (n:=n) ν))
      (fun x : Site 4 n=>v x*‖covariantCurvatureDifference U (x-step ν) μ ν ν‖^2)
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using he.symm
  simp_rw [ht,covariantCurvatureDifference_swap_norm] at h
  rw [sum_comm]
  simp_rw [mul_sum,sum_comm (s:=univ) (t:=univ.erase _)]
  simp_rw [ht]
  rw [h]
  unfold shiftedCurvatureEnergy
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [sum_add_distrib]
  ring

lemma weightedForceEnergy_le_shiftedCurvature {n : ℕ} (U : Link 4 n → SU2)
    {v : Site 4 n → ℝ} (hv : ∀x,0≤v x) :
    weightedForceEnergy U v≤3*shiftedCurvatureEnergy U v := by
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    mul_le_mul_of_nonneg_left (wilsonForce_sq_le U l) (hv l.1))
  have he (x a : ℝ) : x*(3*a)=3*(x*a) := by ring
  simp_rw [he,←mul_sum] at h
  rw [weighted_backwardCurvatureDifference_eq] at h
  exact h

/-- Exact excess of the shifted force weight over the retained cell weight. -/
def forceWeightRemainder {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) (v : Site 4 (doubleIndex n) → ℝ) (C : ℝ) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),
    (max 0 (v (p.1+step p.2.1.1)-C*cellLiftWeight w p)*
        ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖^2+
      max 0 (v (p.1+step p.2.1.2)-C*cellLiftWeight w p)*
        ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖^2)

lemma forceWeightRemainder_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) (v : Site 4 (doubleIndex n) → ℝ) (C : ℝ) :
    0≤forceWeightRemainder U w v C :=
  sum_nonneg (fun _ _=>add_nonneg (mul_nonneg (le_max_left _ _) (sq_nonneg _))
    (mul_nonneg (le_max_left _ _) (sq_nonneg _)))

lemma shiftedCurvatureEnergy_le_cell_remainder {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) (v : Site 4 (doubleIndex n) → ℝ) (C : ℝ) :
    shiftedCurvatureEnergy U v≤C*cellCurvatureEnergy U w+forceWeightRemainder U w v C := by
  have hweight (a b : ℝ) : a≤C*b+max 0 (a-C*b) := by
    have h:=le_max_right (0:ℝ) (a-C*b)
    linarith only [h]
  have hp (p : Plaquette 4 (doubleIndex n)) :=
    add_le_add
      (mul_le_mul_of_nonneg_right (hweight (v (p.1+step p.2.1.1)) (cellLiftWeight w p))
        (sq_nonneg ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.1‖))
      (mul_le_mul_of_nonneg_right (hweight (v (p.1+step p.2.1.2)) (cellLiftWeight w p))
        (sq_nonneg ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 p.2.1.2‖))
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 (doubleIndex n))))=>hp p)
  rw [cellCurvatureEnergy_eq]
  unfold shiftedCurvatureEnergy forceWeightRemainder
  rw [mul_sum,←sum_add_distrib]
  refine h.trans_eq (sum_congr rfl (fun p _=>?_))
  ring

lemma weightedForceEnergy_le_cell_remainder {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) {v : Site 4 (doubleIndex n) → ℝ} (hv : ∀x,0≤v x) (C : ℝ) :
    weightedForceEnergy U v≤3*C*cellCurvatureEnergy U w+3*forceWeightRemainder U w v C := by
  have h1:=weightedForceEnergy_le_shiftedCurvature U hv
  have h2:=mul_le_mul_of_nonneg_left (shiftedCurvatureEnergy_le_cell_remainder U w v C)
    (by norm_num : (0:ℝ)≤3)
  linarith only [h1,h2]

/-- The actual rescaled force payment, with its full shifted cutoff excess retained. -/
theorem weighted_force_le_coherent_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    {v : Site 4 (doubleIndex n) → ℝ} (hv : ∀x,0≤v x) {C : ℝ} (hC : 0≤C) :
    weightedForceEnergy U v≤96*C*
      ((∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*potential (holonomy (fun i=>U (linkAt p i))))-
        weightedCoherentAction U w)+3*forceWeightRemainder U w v C := by
  have h1:=coherent_weighted_both_reserve U hw
  have hQ : 0≤∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*
      potential (holonomy (fun i=>U (linkAt p i)))^2 :=
    sum_nonneg (fun p _=>mul_nonneg (rectanglePull_nonneg hw p) (sq_nonneg _))
  have h2 : cellCurvatureEnergy U w≤32*
      ((∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*potential (holonomy (fun i=>U (linkAt p i))))-
        weightedCoherentAction U w) := by linarith only [h1,hQ]
  have h3:=mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ)≤3) hC)
  have h4:=weightedForceEnergy_le_cell_remainder U w hv C
  linarith only [h3,h4]

lemma im_difference_sq_le_potential (A B : SU2) :
    ‖(quaternion A).im-(quaternion B).im‖^2≤4*(potential A+potential B) := by
  have h:=potential_mul_gap A B
  have hp:=(potential_bounds (A*B)).1
  nlinarith only [h,hp,sq_nonneg (potential A+potential B)]

lemma curvatureDifference_sq_le_action {n : ℕ} (U : Link 4 n → SU2)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    ‖covariantCurvatureDifference U x μ ν δ‖^2≤
      4*(potential (faceAlong U x μ ν)+potential (faceAlong U (x+step δ) μ ν)) := by
  have h:=im_difference_sq_le_potential
    (U (x,δ)*faceAlong U (x+step δ) μ ν*(U (x,δ))⁻¹) (faceAlong U x μ ν)
  rw [WilsonBianchi.potential_conjugate] at h
  change ‖covariantCurvatureDifference U x μ ν δ‖^2≤_ at h
  linarith only [h]

/-- The literal two-endpoint action at fine curvature differences touched by the force cutoff. -/
def forceBoundaryAction {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ) : ℝ :=
  ∑p : Plaquette 4 n,
    ((if 0<v (p.1+step p.2.1.1) then
      potential (faceAlong U p.1 p.2.1.1 p.2.1.2)+
        potential (faceAlong U (p.1+step p.2.1.1) p.2.1.1 p.2.1.2) else 0)+
     (if 0<v (p.1+step p.2.1.2) then
      potential (faceAlong U p.1 p.2.1.1 p.2.1.2)+
        potential (faceAlong U (p.1+step p.2.1.2) p.2.1.1 p.2.1.2) else 0))

lemma forceBoundaryAction_nonneg {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ) :
    0≤forceBoundaryAction U v := by
  apply sum_nonneg
  intro p _
  apply add_nonneg <;> split_ifs
  · exact add_nonneg (potential_bounds _).1 (potential_bounds _).1
  · exact le_rfl
  · exact add_nonneg (potential_bounds _).1 (potential_bounds _).1
  · exact le_rfl

lemma forceWeightRemainder_le_boundary {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    {v : Site 4 (doubleIndex n) → ℝ} (hv : ∀x,0≤v x)
    {C ε : ℝ} (hC : 0≤C) (hε : 0≤ε)
    (hweight : ∀p : Plaquette 4 (doubleIndex n),∀δ : Fin 4,
      v (p.1+step δ)≤C*cellLiftWeight w p+ε) :
    forceWeightRemainder U w v C≤4*ε*forceBoundaryAction U v := by
  have hp (p : Plaquette 4 (doubleIndex n)) (δ : Fin 4) :
      max 0 (v (p.1+step δ)-C*cellLiftWeight w p)*
        ‖covariantCurvatureDifference U p.1 p.2.1.1 p.2.1.2 δ‖^2≤4*ε*
      (if 0<v (p.1+step δ) then
        potential (faceAlong U p.1 p.2.1.1 p.2.1.2)+
          potential (faceAlong U (p.1+step δ) p.2.1.1 p.2.1.2) else 0) := by
    by_cases hpos : 0<v (p.1+step δ)
    · rw [ite_eq_left hpos]
      have hrem : max 0 (v (p.1+step δ)-C*cellLiftWeight w p)≤ε :=
        max_le hε (by linarith only [hweight p δ])
      have h:=mul_le_mul hrem (curvatureDifference_sq_le_action U p.1 p.2.1.1 p.2.1.2 δ)
        (sq_nonneg _) hε
      nlinarith only [h]
    · have hz : v (p.1+step δ)=0 := le_antisymm (le_of_not_gt hpos) (hv _)
      have hsub : v (p.1+step δ)-C*cellLiftWeight w p≤0 := by
        rw [hz,zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hC (cellLiftWeight_nonneg hw p))
      rw [ite_eq_right hpos,max_eq_left hsub,zero_mul,mul_zero]
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 (doubleIndex n))))=>
    add_le_add (hp p p.2.1.1) (hp p p.2.1.2))
  simpa only [forceWeightRemainder,forceBoundaryAction,←mul_add,←mul_sum] using h

/-- Actual local force control; all cutoff contacts are paid by explicit fine action. -/
theorem weighted_force_le_reserve_boundary {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p)
    {v : Site 4 (doubleIndex n) → ℝ} (hv : ∀x,0≤v x)
    {C ε : ℝ} (hC : 0≤C) (hε : 0≤ε)
    (hweight : ∀p : Plaquette 4 (doubleIndex n),∀δ : Fin 4,
      v (p.1+step δ)≤C*cellLiftWeight w p+ε) :
    weightedForceEnergy U v≤96*C*
      ((∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*potential (holonomy (fun i=>U (linkAt p i))))-
        weightedCoherentAction U w)+12*ε*forceBoundaryAction U v := by
  have h1:=weighted_force_le_coherent_reserve U hw hv hC
  have h2:=forceWeightRemainder_le_boundary U hw hv hC hε hweight
  linarith only [h1,h2]

/-- Actual Wilson action of one plaquette, retained only when its base lies in the given ball. -/
def ballActionTerm {n : ℕ} (U : Link 4 n → SU2) (c : Site 4 n) (R : ℝ) (p : Plaquette 4 n) : ℝ :=
  if dist ((p.1,0) : Link 4 n) (c,0)≤R then potential (holonomy (fun i=>U (linkAt p i))) else 0

def ballWilsonAction {n : ℕ} (U : Link 4 n → SU2) (c : Site 4 n) (R : ℝ) : ℝ :=
  ∑p : Plaquette 4 n,ballActionTerm U c R p

lemma ballActionTerm_nonneg {n : ℕ} (U : Link 4 n → SU2) (c : Site 4 n) (R : ℝ) (p : Plaquette 4 n) :
    0≤ballActionTerm U c R p := by
  unfold ballActionTerm
  split_ifs
  · exact (potential_bounds _).1
  · exact le_rfl

lemma ballWilsonAction_nonneg {n : ℕ} (U : Link 4 n → SU2) (c : Site 4 n) (R : ℝ) :
    0≤ballWilsonAction U c R := sum_nonneg (fun p _=>ballActionTerm_nonneg U c R p)

lemma ballWilsonAction_mono {n : ℕ} (U : Link 4 n → SU2) (c : Site 4 n) {R S : ℝ} (hRS : R≤S) :
    ballWilsonAction U c R≤ballWilsonAction U c S := by
  apply sum_le_sum
  intro p _
  unfold ballActionTerm
  split_ifs with hR hS
  · rfl
  · exact (hS (hR.trans hRS)).elim
  · exact (potential_bounds _).1
  · exact le_rfl

lemma sum_plane_site_shift {n : ℕ} (f : Plaquette 4 n → ℝ) (δ : Plane 4 → Fin 4) :
    (∑p : Plaquette 4 n,f (p.1+step (δ p.2),p.2))=∑p,f p := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Plane 4)))]
  apply sum_congr rfl
  intro a _
  exact Equiv.sum_comp (Equiv.addRight (step (n:=n) (δ a))) (fun x=>f (x,a))

lemma forceBoundaryAction_le_ball {n : ℕ} (U : Link 4 n → SU2) (v : Site 4 n → ℝ)
    (c : Site 4 n) (R : ℝ)
    (hv : ∀x,0<v x → dist ((x,0) : Link 4 n) (c,0)≤R) :
    forceBoundaryAction U v≤4*ballWilsonAction U c (R+1) := by
  have hp (p : Plaquette 4 n) (δ : Fin 4) :
      (if 0<v (p.1+step δ) then
        potential (faceAlong U p.1 p.2.1.1 p.2.1.2)+
          potential (faceAlong U (p.1+step δ) p.2.1.1 p.2.1.2) else 0)≤
      ballActionTerm U c (R+1) p+ballActionTerm U c (R+1) (p.1+step δ,p.2) := by
    by_cases hpos : 0<v (p.1+step δ)
    · have hnext : dist ((p.1+step δ,0) : Link 4 n) (c,0)≤R+1 :=
        (hv _ hpos).trans (by linarith)
      have hbase : dist ((p.1,0) : Link 4 n) (c,0)≤R+1 := by
        have he:=step_base_dist_le p.1 δ (0 : Fin 4) 0
        rw [dist_comm] at he
        exact (dist_triangle _ (p.1+step δ,0) _).trans (by linarith only [he,hv _ hpos])
      simp only [ite_eq_left hpos,ballActionTerm,ite_eq_left hbase,ite_eq_left hnext]
      rw [faceAlong_eq_holonomy U p,faceAlong_eq_holonomy U (p.1+step δ,p.2)]
    · rw [ite_eq_right hpos]
      exact add_nonneg (ballActionTerm_nonneg _ _ _ _) (ballActionTerm_nonneg _ _ _ _)
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    add_le_add (hp p p.2.1.1) (hp p p.2.1.2))
  simp only [sum_add_distrib] at h
  rw [sum_plane_site_shift (ballActionTerm U c (R+1)) (fun a=>a.1.1),
    sum_plane_site_shift (ballActionTerm U c (R+1)) (fun a=>a.1.2)] at h
  unfold forceBoundaryAction ballWilsonAction
  simp only [sum_add_distrib]
  linarith only [h]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedDissipation SU2WilsonAveragedCurvature SU2WilsonBlockIntegration

/-- The actual weighted fine-to-coherent action reserve. -/
def weightedCoherentReserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (w : Plaquette 4 n → ℝ) : ℝ :=
  (∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*potential (holonomy (fun i=>U (linkAt p i))))-
    weightedCoherentAction U w

lemma weightedCoherentReserve_nonneg {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) : 0≤weightedCoherentReserve U w := by
  have h:=coherent_weighted_both_reserve U hw
  have hQ : 0≤∑p : Plaquette 4 (doubleIndex n),rectanglePull w p*
      potential (holonomy (fun i=>U (linkAt p i)))^2 :=
    sum_nonneg (fun p _=>mul_nonneg (rectanglePull_nonneg hw p) (sq_nonneg _))
  have hE:=cellCurvatureEnergy_nonneg U hw
  unfold weightedCoherentReserve
  linarith only [h,hQ,hE]

def weightedWilsonAction {n : ℕ} (U : Link 4 n → SU2) (w : Plaquette 4 n → ℝ) : ℝ :=
  ∑p : Plaquette 4 n,w p*potential (holonomy (fun i=>U (linkAt p i)))


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
