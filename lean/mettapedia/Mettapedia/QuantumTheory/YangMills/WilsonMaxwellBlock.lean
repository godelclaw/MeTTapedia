import Mettapedia.ProbabilityTheory.Moments.Gaussian
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed

/-!
# Maxwell fluctuations inside the scale-two Wilson integration fiber

The linear block map is the derivative of the existing ordered two-link
product at the identity. Gauge directions preserving this block must be
removed before asking for a fluctuation gap. A local coordinate-path gauge
expresses the remaining fine links through nearby plaquette curls.
The normalized physical Gaussian has exponentially decaying curvature
covariance, with explicit constants independent of volume. Its local
plaquette operator uses the projection onto disjoint eliminated link pairs;
no locality is assigned to the orthogonal gauge projection.

The quadratic theory here is at the trivial background. Its estimates do
not assert nonlinear weak-coupling entrance or a continuum mass gap.
-/
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology Matrix.Norms.Elementwise

namespace Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot

variable {d n : ℕ}

/-- The derivative of ordered multiplication at the trivial connection. -/
def linearBlock {V : Type*} [Add V] (A : Link d (doubleIndex n) → V) : Link d n → V :=
  fun l => A (blockEdge l 0) + A (blockEdge l 1)

def gradient {V : Type*} [AddCommGroup V] (φ : Site d n → V) : Link d n → V :=
  fun l => φ (l.1 + step l.2) - φ l.1

def curlAt {V : Type*} [AddCommGroup V] (A : Link d n → V)
    (x : Site d n) (μ ν : Fin d) : V :=
  A (x, μ) + A (x + step μ, ν) - A (x + step ν, μ) - A (x, ν)

def curl {V : Type*} [AddCommGroup V] (A : Link d n → V) (p : Plaquette d n) : V :=
  curlAt A p.1 p.2.1.1 p.2.1.2

theorem linearBlock_gradient {V : Type*} [AddCommGroup V]
    (φ : Site d (doubleIndex n) → V) :
    linearBlock (gradient φ) = gradient (fun x => φ (doubleSite x)) := by
  funext l
  simp only [linearBlock, gradient, blockEdge_zero, blockEdge_one]
  rw [← blockEdge_endpoint l]
  simp only [blockEdge_one]
  abel

theorem curlAt_gradient {V : Type*} [AddCommGroup V]
    (φ : Site d n → V) (x : Site d n) (μ ν : Fin d) :
    curlAt (gradient φ) x μ ν = 0 := by
  unfold curlAt gradient
  simp only [add_right_comm x (step μ) (step ν)]
  abel

theorem curl_gradient {V : Type*} [AddCommGroup V] (φ : Site d n → V) :
    curl (gradient φ) = 0 := by
  funext p
  exact curlAt_gradient φ p.1 p.2.1.1 p.2.1.2

/-- The derivative statement uses the actual SU(2) matrix paths and block map. -/
theorem hasDerivAt_blockField (U : ℝ → Link d (doubleIndex n) → SU2)
    (A : Link d (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0) (l : Link d n) :
    HasDerivAt (fun t => (blockField (U t) l).val) (linearBlock A l) 0 := by
  simpa only [blockField, linearBlock, Submonoid.coe_mul, hzero, Submonoid.coe_one,
    mul_one, one_mul] using
    hasDerivAt_matrix_mul (hderiv (blockEdge l 0)) (hderiv (blockEdge l 1))

/-- A path in the exact identity block fiber necessarily has derivative in ker Q. -/
theorem linearBlock_eq_zero_of_constant_block (U : ℝ → Link d (doubleIndex n) → SU2)
    (A : Link d (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (hblock : ∀ t, blockField (U t) = 1) : linearBlock A = 0 := by
  funext l
  have h := hasDerivAt_blockField U A hzero hderiv l
  have hf : (fun t => (blockField (U t) l).val) =
      (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext t
    rw [hblock]
    rfl
  rw [hf] at h
  exact h.unique (hasDerivAt_const_matrix 1 0)

/-- The derivative of all successive ordered blocks at the trivial connection. -/
def iteratedLinearBlock {V : Type*} [Add V] (n : ℕ) :
    (j : ℕ) → (Link d (scaleIndex n j) → V) → Link d n → V
  | 0, A => A
  | j+1, A => iteratedLinearBlock n j (linearBlock A)

/-- The composite linear block transports exact gauge gradients to the
gradient of the restricted coarse gauge potential. -/
theorem iteratedLinearBlock_gradient {V : Type*} [AddCommGroup V] (n : ℕ) : ∀ j
    (φ : Site d (scaleIndex n j) → V),
    iteratedLinearBlock n j (gradient φ) = gradient (fun x => φ (scaleSite n j x)) := by
  intro j
  induction j with
  | zero => intro φ; rfl
  | succ j ih =>
    intro φ
    dsimp only [scaleIndex] at φ ⊢
    change iteratedLinearBlock n j (linearBlock (gradient φ)) = _
    rw [linearBlock_gradient, ih]
    rfl

/-- A transverse vector potential carried only by direction-zero links. -/
def axialField {V : Type*} [Zero V] (f : Site d n → V) : Link (d+1) n → V :=
  fun l => if l.2=0 then f (transverseSite l.1) else 0

theorem linearBlock_axialField {V : Type*} [AddZeroClass V]
    (f : Site d (doubleIndex n) → V) :
    linearBlock (axialField f) = axialField (fun x => f (doubleSite x)+f (doubleSite x)) := by
  funext l
  by_cases h : l.2=0
  · simp [linearBlock, axialField, blockEdge_zero, blockEdge_one, h]
  · simp [linearBlock, axialField, blockEdge_zero, blockEdge_one, h]

theorem iteratedLinearBlock_axialField {V : Type*} [AddMonoid V] (n : ℕ) : ∀ j
    (f : Site d (scaleIndex n j) → V),
    iteratedLinearBlock n j (axialField f) = axialField (fun x => (2^j) • f (scaleSite n j x)) := by
  intro j
  induction j with
  | zero =>
    intro f
    dsimp only [scaleIndex] at f ⊢
    simp only [iteratedLinearBlock, scaleSite_zero, pow_zero, one_nsmul]
  | succ j ih =>
    intro f
    dsimp only [scaleIndex] at f ⊢
    change iteratedLinearBlock n j (linearBlock (axialField f)) = _
    calc
      _ = iteratedLinearBlock n j (axialField (fun x => f (doubleSite x)+f (doubleSite x))) :=
        congrArg (iteratedLinearBlock n j) (linearBlock_axialField f)
      _ = axialField (fun x => (2^j) • (f (doubleSite (scaleSite n j x))+f (doubleSite (scaleSite n j x)))) := ih _
      _ = _ := by
        congr 1
        funext x
        rw [← two_nsmul, ← mul_nsmul]
        change _ = (2^(j+1)) • f (doubleSite (scaleSite n j x))
        rw [pow_succ, mul_comm (2^j) 2]


/-- Embed a real bond field in a fixed SU(2) one-parameter subgroup. -/
def cartanConnection {d n : ℕ} (A : Link d n → ℝ) : Link d n → SU2 := fun l=>su2CartanElement (A l)

theorem holonomy_cartanConnection {d n : ℕ} (A : Link d n → ℝ) (p : Plaquette d n) :
    holonomy (fun i=>cartanConnection A (linkAt p i))=su2CartanElement (curl A p) := by
  simp only [cartanConnection,holonomy,←su2CartanElement_neg,←su2CartanElement_add]
  simp only [curl,curlAt,linkAt,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,sub_eq_add_neg]

theorem blockField_cartanConnection {d n : ℕ} (A : Link d (doubleIndex n) → ℝ) :
    blockField (cartanConnection A)=cartanConnection (linearBlock A) := by
  funext l
  exact (su2CartanElement_add _ _).symm

theorem iteratedBlock_cartanConnection {d n : ℕ} : ∀ j (A : Link d (scaleIndex n j) → ℝ),
    iteratedBlock n j (cartanConnection A)=cartanConnection (iteratedLinearBlock n j A) := by
  intro j
  induction j with
  | zero => intro A; rfl
  | succ j ih =>
    intro A
    dsimp only [scaleIndex] at A ⊢
    change iteratedBlock n j (blockField (cartanConnection A))=_
    rw [blockField_cartanConnection,ih]
    rfl

/-- The finite-depth linear map is the genuine derivative of the nonlinear
SU(2) ordered-product map, with no abelian replacement of the group law. -/
theorem hasDerivAt_iteratedBlock (n : ℕ) : ∀ j
    (U : ℝ → Link d (scaleIndex n j) → SU2)
    (A : Link d (scaleIndex n j) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l=1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0) (l : Link d n),
    HasDerivAt (fun t => (iteratedBlock n j (U t) l).val) (iteratedLinearBlock n j A l) 0 := by
  intro j
  induction j with
  | zero => intro U A hzero hderiv l; exact hderiv l
  | succ j ih =>
    intro U A hzero hderiv l
    dsimp only [scaleIndex] at U A hzero hderiv ⊢
    exact ih (fun t => blockField (U t)) (linearBlock A)
      (fun l => by simp [blockField, hzero]) (hasDerivAt_blockField U A hzero hderiv) l


/-- Infinitesimal gauge motions which leave the retained links fixed. -/
def FiberGauge (n : ℕ) (φ : Site 4 (doubleIndex n) → ℝ) : Prop :=
  linearBlock (gradient φ) = 0

/-! ## Sparse lifts through repeated anchored paths -/

namespace PathBlock
def scalarEnergy {M d : ℕ} [NeZero M] (f : (Fin d → ZMod M) → ℝ) : ℝ :=
  ∑ μ, ∑ x, (f (x+Pi.single μ 1)-f x)^2

theorem scalarEnergy_le_four_mass {M d : ℕ} [NeZero M] (f : (Fin d → ZMod M) → ℝ) :
    scalarEnergy f ≤ 4*(d:ℝ)*∑ x,f x^2 := by
  have hμ (μ : Fin d) : (∑ x,(f (x+Pi.single μ 1)-f x)^2) ≤ 4*∑ x,f x^2 := by
    calc
      _ ≤ ∑ x, (2*f (x+Pi.single μ 1)^2+2*f x^2) := by
        apply sum_le_sum
        intro x _
        nlinarith [sq_nonneg (f (x+Pi.single μ 1)+f x)]
      _ = _ := by
        have hs := Equiv.sum_comp (Equiv.addRight (Pi.single μ (1:ZMod M) : Fin d → ZMod M)) (fun x => f x^2)
        change (∑ x : Fin d → ZMod M,f (x+(Pi.single μ (1:ZMod M) : Fin d → ZMod M))^2)=∑ x,f x^2 at hs
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs]
        ring
  calc
    _ ≤ ∑ μ : Fin d, 4*∑ x,f x^2 := sum_le_sum fun μ _ => hμ μ
    _ = _ := by simp; ring

lemma sum_tuple_cons {M k : ℕ} [NeZero M] (f : (Fin (k+1) → ZMod M) → ℝ) :
    ∑ x,f x = ∑ a : ZMod M, ∑ y : Fin k → ZMod M,f (Fin.cons a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ZMod M))]
  rw [Fintype.sum_prod_type]
  rfl

lemma sum_tail {M k : ℕ} [NeZero M] (f : (Fin k → ZMod M) → ℝ) :
    ∑ x : Fin (k+1) → ZMod M, f (Fin.tail x) = (M:ℝ)*∑ y,f y := by
  rw [sum_tuple_cons]
  simp only [Fin.tail_cons, sum_const, card_univ, ZMod.card, nsmul_eq_mul]


open StrongCouplingCrossing WilsonDyadicGeometry

lemma sum_axialField_sq {n : ℕ} (f : Site 3 n → ℝ) :
    ∑ l : Link 4 n,axialField f l^2 = (n+3:ℝ)*∑ x,f x^2 := by
  rw [Fintype.sum_prod_type]
  simp only [axialField, ite_pow, zero_pow (by decide : 2≠0), sum_ite_eq', mem_univ,
    ite_eq_left]
  change (∑ x : Site 4 n,f (Fin.tail x)^2)=(n+3:ℝ)*∑ x,f x^2
  simpa only [Nat.cast_add, Nat.cast_ofNat] using sum_tail (fun x : Site 3 n => f x^2)

theorem axialField_orthogonal_gradient {n : ℕ} (f : Site 3 n → ℝ) (φ : Site 4 n → ℝ) :
    ∑ l : Link 4 n,axialField f l*gradient φ l = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [axialField, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_eq_left, gradient]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  have h := Equiv.sum_comp (Equiv.addRight (step (n:=n) (0:Fin 4)))
    (fun x : Site 4 n => f (transverseSite x)*φ x)
  change (∑ x,f (transverseSite (x+step (n:=n) (0:Fin 4)))*φ (x+step 0))=
    ∑ x,f (transverseSite x)*φ x at h
  simp only [transverseSite_add_step_zero] at h
  rw [h, sub_self]

lemma transverseSite_add_step_succ {n : ℕ} (x : Site 4 n) (μ : Fin 3) :
    transverseSite (x+step μ.succ) = transverseSite x+Pi.single μ 1 := by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp [transverseSite, step]
  · simp [transverseSite, step, h]

lemma curlAt_axial_zero_succ {n : ℕ} (f : Site 3 n → ℝ) (x : Site 4 n) (μ : Fin 3) :
    curlAt (axialField f) x 0 μ.succ = f (transverseSite x)-f (transverseSite x+Pi.single μ 1) := by
  simp [curlAt, axialField, transverseSite_add_step_succ]

lemma curlAt_axial_succ_succ {n : ℕ} (f : Site 3 n → ℝ) (x : Site 4 n) (μ ν : Fin 3) :
    curlAt (axialField f) x μ.succ ν.succ = 0 := by
  simp [curlAt, axialField]

lemma sum_plane_four (f : Plane 4 → ℝ) :
    ∑ p,f p = f ⟨(0,1),by decide⟩ + f ⟨(0,2),by decide⟩ + f ⟨(0,3),by decide⟩ +
      f ⟨(1,2),by decide⟩ + f ⟨(1,3),by decide⟩ + f ⟨(2,3),by decide⟩ := by
  have h : (univ : Finset (Plane 4)) =
      {⟨(0,1),by decide⟩, ⟨(0,2),by decide⟩, ⟨(0,3),by decide⟩,
       ⟨(1,2),by decide⟩, ⟨(1,3),by decide⟩, ⟨(2,3),by decide⟩} := by decide
  rw [h]
  simp [add_assoc]

set_option maxHeartbeats 1200000 in
theorem sum_curl_axialField_sq {n : ℕ} (f : Site 3 n → ℝ) :
    ∑ p : Plaquette 4 n,curl (axialField f) p^2 = (n+3:ℝ)*scalarEnergy f := by
  have hp (x : Site 4 n) : (∑ p : Plane 4,curlAt (axialField f) x p.1.1 p.1.2^2) =
      ∑ μ : Fin 3,(f (transverseSite x+Pi.single μ 1)-f (transverseSite x))^2 := by
    rw [sum_plane_four, Fin.sum_univ_three]
    simp only [show (1:Fin 4)=(0:Fin 3).succ from rfl,
      show (2:Fin 4)=(1:Fin 3).succ from rfl, show (3:Fin 4)=(2:Fin 3).succ from rfl,
      curlAt_axial_zero_succ, curlAt_axial_succ_succ, zero_pow (by decide : 2≠0), add_zero]
    ring
  rw [Fintype.sum_prod_type]
  change (∑ x,∑ p : Plane 4,curlAt (axialField f) x p.1.1 p.1.2^2)=_
  simp_rw [hp]
  change (∑ x : Site 4 n,(fun y : Site 3 n => ∑ μ : Fin 3,(f (y+Pi.single μ 1)-f y)^2) (Fin.tail x))=_
  calc
    _ = ((n+3:ℕ):ℝ)*(∑ y : Site 3 n,∑ μ : Fin 3,(f (y+Pi.single μ 1)-f y)^2) :=
      sum_tail (M:=n+3) (k:=3) (fun y : Site 3 n => ∑ μ : Fin 3,(f (y+Pi.single μ 1)-f y)^2)
    _ = _ := by rw [sum_comm]; simp only [Nat.cast_add, Nat.cast_ofNat, scalarEnergy]



/-- A fine axial field supported only on the transverse anchors sampled by the block. -/
def sparseLift {n : ℕ} (j : ℕ) (f : Site 3 n → ℝ) : Link 4 (scaleIndex n j) → ℝ :=
  axialField (fun x => sparseScale j f x/(2:ℝ)^j)

theorem iteratedLinearBlock_sparseLift {n : ℕ} (j : ℕ) (f : Site 3 n → ℝ) :
    iteratedLinearBlock n j (sparseLift j f) = axialField f := by
  rw [sparseLift,iteratedLinearBlock_axialField]
  congr 1
  funext x
  simp only [sparseScale_anchor]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem curlEnergy_sparseLift_le {n : ℕ} (j : ℕ) (f : Site 3 n → ℝ) :
    (∑ p : Plaquette 4 (scaleIndex n j), curl (sparseLift j f) p^2) ≤
      (12/(2:ℝ)^j)*(∑ l : Link 4 n,axialField f l^2) := by
  have hm : (∑ x : Site 3 (scaleIndex n j),(sparseScale j f x/(2:ℝ)^j)^2)=
      (∑ x : Site 3 n,f x^2)/((2:ℝ)^j)^2 := by
    simp_rw [div_pow]
    rw [←sum_div, sum_sparseScale_sq]
  have he := scalarEnergy_le_four_mass (fun x : Site 3 (scaleIndex n j) => sparseScale j f x/(2:ℝ)^j)
  rw [hm] at he
  norm_num only [Nat.cast_ofNat] at he
  rw [sparseLift,sum_curl_axialField_sq,sum_axialField_sq]
  have hside : (scaleIndex n j:ℝ)+3=(2:ℝ)^j*(n+3) := by
    exact_mod_cast scaleIndex_side n j
  rw [hside]
  calc
    _ ≤ ((2:ℝ)^j*(n+3))*(12*((∑ x : Site 3 n,f x^2)/((2:ℝ)^j)^2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

/-- Two opposite transverse lines on the fixed coarse torus of side six. -/
def oddLine : Site 3 3 := step 0

def oppositeOddLine : Site 3 3 := -step 0

lemma oddLine_ne_opposite : oddLine≠oppositeOddLine := by
  intro h
  have h0 := congrFun h 0
  change (1:ZMod 6) = -1 at h0
  exact (by decide : (1:ZMod 6)≠-1) h0

lemma oddLine_ne_zero : oddLine≠0 := by
  intro h
  have h0 := congrFun h 0
  change (1:ZMod 6) = 0 at h0
  exact (by decide : (1:ZMod 6)≠0) h0

lemma oppositeOddLine_ne_zero : oppositeOddLine≠0 := by
  intro h
  have h0 := congrFun h 0
  change (-1:ZMod 6) = 0 at h0
  exact (by decide : (-1:ZMod 6)≠0) h0

def oddProfile (t : ℝ) (x : Site 3 3) : ℝ :=
  (if x=oddLine then t else 0)-(if x=oppositeOddLine then t else 0)

lemma oddProfile_sq (t : ℝ) (x : Site 3 3) :
    oddProfile t x^2=(if x=oddLine then t^2 else 0)+(if x=oppositeOddLine then t^2 else 0) := by
  by_cases ha : x=oddLine
  · have hb : x≠oppositeOddLine := fun hb=>oddLine_ne_opposite (ha.symm.trans hb)
    simp [oddProfile,ha,oddLine_ne_opposite]
  · by_cases hb : x=oppositeOddLine <;>
      simp [oddProfile,ha,hb,oddLine_ne_opposite,Ne.symm oddLine_ne_opposite]

lemma sum_oddProfile_sq (t : ℝ) : ∑ x,oddProfile t x^2=2*t^2 := by
  simp_rw [oddProfile_sq]
  rw [sum_add_distrib]
  simp
  ring

lemma sum_oddProfile (t : ℝ) : ∑ x,oddProfile t x=0 := by
  simp [oddProfile,sum_sub_distrib]

lemma oddProfile_doubleSite (t : ℝ) (x : Site 3 0) : oddProfile t (doubleSite x)=0 := by
  have ha : doubleSite x≠oddLine := by
    intro h
    have hv := congrArg (fun y=> (y 0).val) h
    change (doubleCoordinate 0 (x 0)).val=(oddLine 0).val at hv
    rw [val_doubleCoordinate] at hv
    change 2*(x 0).val=1 at hv
    omega
  have hb : doubleSite x≠oppositeOddLine := by
    intro h
    have hv := congrArg (fun y=> (y 0).val) h
    change (doubleCoordinate 0 (x 0)).val=(oppositeOddLine 0).val at hv
    rw [val_doubleCoordinate] at hv
    change 2*(x 0).val=5 at hv
    omega
  simp [oddProfile,ha,hb]

theorem linearBlock_oddProfile (t : ℝ) : linearBlock (n:=0) (axialField (oddProfile t))=0 := by
  rw [linearBlock_axialField]
  funext l
  simp [oddProfile_doubleSite,axialField]

theorem curl_oddProfile (t : ℝ) : curlAt (axialField (oddProfile t)) 0 0 1=-t := by
  change curlAt (axialField (oddProfile t)) 0 0 (0:Fin 3).succ=-t
  rw [curlAt_axial_zero_succ]
  have he : transverseSite (0 : Site 4 3)+(Pi.single (0:Fin 3) (1:ZMod 6) : Site 3 3)=oddLine := by
    ext μ
    by_cases h : μ=0 <;> simp [transverseSite,oddLine,step,h]
  rw [he]
  have hz : transverseSite (0 : Site 4 3)=(0 : Site 3 3) := rfl
  rw [hz]
  simp [oddProfile,oddLine_ne_opposite,Ne.symm oddLine_ne_zero,
    Ne.symm oppositeOddLine_ne_zero]

theorem sum_axial_oddProfile_sq (t : ℝ) : ∑ l : Link 4 3,axialField (oddProfile t) l^2=12*t^2 := by
  rw [sum_axialField_sq,sum_oddProfile_sq]
  ring

end PathBlock

namespace Cell

abbrev Corner := Fin 4 → Fin 2
abbrev Field := BlockVertex → Fin 4 → ℝ

def zero : BlockVertex := ![0, 0, 0, 0]

def corner (b : Corner) : BlockVertex :=
  ![⟨(b 0).val, by omega⟩, ⟨(b 1).val, by omega⟩,
    ⟨(b 2).val, by omega⟩, ⟨(b 3).val, by omega⟩]

def next (v : BlockVertex) (μ : Fin 4) : BlockVertex :=
  ![if μ = 0 then v 0 + 1 else v 0, if μ = 1 then v 1 + 1 else v 1,
    if μ = 2 then v 2 + 1 else v 2, if μ = 3 then v 3 + 1 else v 3]

def pathOrigin (v : BlockVertex) (μ : Fin 4) : BlockVertex :=
  ![if 0 < μ then v 0 else if v 0 = 2 then 2 else 0,
    if 1 < μ then v 1 else if v 1 = 2 then 2 else 0,
    if 2 < μ then v 2 else if v 2 = 2 then 2 else 0,
    if 3 < μ then v 3 else if v 3 = 2 then 2 else 0]

/-- Integrate the coordinate path from the even corner to v. -/
def potential {V : Type*} [AddCommMonoid V] (F : BlockVertex → Fin 4 → V) (v : BlockVertex) : V :=
  ∑ μ : Fin 4, if v μ = 1 then F (pathOrigin v μ) μ else 0

def block (F : Field) (μ : Fin 4) : ℝ := F zero μ + F (next zero μ) μ

def curl (F : Field) (v : BlockVertex) (μ ν : Fin 4) : ℝ :=
  F v μ + F (next v μ) ν - F (next v ν) μ - F v ν

def pathPrefix (b : Corner) (ν : Fin 4) : BlockVertex :=
  ![if 0 < ν then corner b 0 else 0, if 1 < ν then corner b 1 else 0,
    if 2 < ν then corner b 2 else 0, if 3 < ν then corner b 3 else 0]

def shiftedPrefix (b : Corner) (ν μ : Fin 4) (j : Fin 2) : BlockVertex :=
  ![if μ = 0 then ⟨j.val, by omega⟩ else pathPrefix b ν 0,
    if μ = 1 then ⟨j.val, by omega⟩ else pathPrefix b ν 1,
    if μ = 2 then ⟨j.val, by omega⟩ else pathPrefix b ν 2,
    if μ = 3 then ⟨j.val, by omega⟩ else pathPrefix b ν 3]

/-- The small coordinate rectangles swept out when reordering the path.
There are at most eight slots; unused slots are exactly zero. -/
def term (F : Field) (b : Corner) (μ ν : Fin 4) (j : Fin 2) : ℝ :=
  if b ν = 0 then 0 else
  if μ < ν then if j = 0 then -curl F (pathPrefix b ν) μ ν else 0 else
  if ν < μ ∧ b μ = 1 then curl F (shiftedPrefix b ν μ j) ν μ else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Finite Stokes identity on the existing 3^4 pilot cell. -/
theorem path_identity (F : Field) (b : Corner) (μ : Fin 4) :
    F (corner b) μ - (potential F (next (corner b) μ) - potential F (corner b)) =
      (if b μ = 1 then block F μ else 0) + ∑ ν : Fin 4, ∑ j : Fin 2, term F b μ ν j := by
  have hb : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  rw [hb]
  generalize b 0 = a, b 1 = c, b 2 = e, b 3 = f
  fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;> fin_cases μ <;>
    norm_num [corner, potential, next, pathOrigin, term, block, zero, curl, pathPrefix,
      shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    norm_num only [Fin.ext_iff, Fin.lt_def, Fin.val_add, Fin.coe_ofNat_eq_mod,
      Fin.val_zero, Fin.val_one, ite_true, ite_false, Matrix.vecCons, Matrix.vecHead,
      Matrix.vecTail] <;> norm_num <;> ring!

@[simp] theorem corner_apply (b : Corner) (i : Fin 4) :
    (corner b i).val = (b i).val := by fin_cases i <;> rfl
@[simp] theorem next_apply (v : BlockVertex) (μ i : Fin 4) :
    next v μ i = if μ = i then v i + 1 else v i := by fin_cases i <;> rfl
@[simp] theorem pathOrigin_apply (v : BlockVertex) (μ i : Fin 4) :
    pathOrigin v μ i = if i < μ then v i else if v i = 2 then 2 else 0 := by
  fin_cases i <;> rfl
@[simp] theorem pathPrefix_apply (b : Corner) (ν i : Fin 4) :
    pathPrefix b ν i = if i < ν then corner b i else 0 := by fin_cases i <;> rfl
@[simp] theorem shiftedPrefix_apply (b : Corner) (ν μ i : Fin 4) (j : Fin 2) :
    shiftedPrefix b ν μ j i = if μ = i then ⟨j.val, by omega⟩ else pathPrefix b ν i := by
  fin_cases i <;> rfl
end Cell

/-- Embed the closed pilot cell at a coarse site, including the periodic seam. -/
def embed (y : Site 4 n) (v : BlockVertex) : Site 4 (doubleIndex n) :=
  fun i => doubleCoordinate n (y i) + (v i).val

/-- The unique parity corner of a fine vertex. -/
def parity (x : Site 4 (doubleIndex n)) : Cell.Corner :=
  fun i => ⟨(x i).val % 2, Nat.mod_lt _ (by decide)⟩

def lowerSite (x : Site 4 (doubleIndex n)) : Site 4 n :=
  fun i => halfCoordinate n (x i)

lemma parity_add_step_of_ne (x : Site 4 (doubleIndex n)) (μ ν : Fin 4) (hνμ : ν≠μ) :
    parity (x+step μ) ν=parity x ν := by
  simp [parity,step,hνμ]

lemma lowerSite_add_step (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    lowerSite (x+step μ)=lowerSite x+(if parity x μ=1 then step μ else 0) := by
  funext i
  by_cases hi : i=μ
  · subst i
    have hp : parity x μ=1 ↔ (x μ).val%2=1 := by
      constructor
      · intro h;exact congrArg Fin.val h
      · intro h;exact Fin.ext h
    simp only [lowerSite,Pi.add_apply,step,ite_true,halfCoordinate_add_one,hp]
    split_ifs <;> simp [step]
  · by_cases hp : parity x μ=1 <;> simp [lowerSite,step,hi,hp]

theorem parity_embed (y : Site 4 n) (v : BlockVertex) (i : Fin 4) :
    (parity (embed y v) i).val = (v i).val % 2 := by
  change (doubleCoordinate n (y i) + ((v i).val : ZMod (doubleIndex n + 3))).val % 2 = _
  rw [doubleCoordinate_apply, ← Nat.cast_add, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by dsimp [doubleIndex]; omega : 2 ∣ doubleIndex n + 3)]
  omega

theorem embed_corner_parity (y : Site 4 n) (b : Cell.Corner) :
    parity (embed y (Cell.corner b)) = b := by
  funext i
  apply Fin.ext
  rw [parity_embed, Cell.corner_apply, Nat.mod_eq_of_lt (b i).isLt]

theorem embed_corner_lowerSite (y : Site 4 n) (b : Cell.Corner) :
    lowerSite (embed y (Cell.corner b)) = y := by
  funext i
  apply ZMod.val_injective
  change (halfCoordinate n _).val = _
  rw [val_halfCoordinate]
  change (doubleCoordinate n (y i) + ((Cell.corner b i).val : ZMod (doubleIndex n + 3))).val / 2 = _
  rw [doubleCoordinate_apply, Cell.corner_apply, ← Nat.cast_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have hy := (y i).val_lt; have hb := (b i).isLt; dsimp [doubleIndex]; omega)]
  have hb := (b i).isLt
  omega

@[simp] lemma lowerSite_doubleSite (y : Site 4 n) : lowerSite (doubleSite y)=y := by
  have he : embed y (Cell.corner (0 : Cell.Corner))=doubleSite y := by
    funext i
    simp [embed,Cell.corner_apply,doubleSite]
  simpa only [he] using embed_corner_lowerSite y (0 : Cell.Corner)

theorem embed_lowerSite_parity (x : Site 4 (doubleIndex n)) :
    embed (lowerSite x) (Cell.corner (parity x)) = x := by
  funext i
  simp only [embed, lowerSite, doubleCoordinate_apply, val_halfCoordinate, Cell.corner_apply,
    parity]
  rw [← Nat.cast_add, Nat.div_add_mod]
  exact ZMod.natCast_zmod_val (x i)

/-- Disjoint parity cells partition every fine torus, uniformly in its size. -/
def siteEquiv (n : ℕ) : Site 4 n × Cell.Corner ≃ Site 4 (doubleIndex n) where
  toFun p := embed p.1 (Cell.corner p.2)
  invFun x := (lowerSite x, parity x)
  left_inv p := by simp [embed_corner_lowerSite, embed_corner_parity]
  right_inv := embed_lowerSite_parity

theorem embed_injective (v : BlockVertex) : Function.Injective (fun y : Site 4 n => embed y v) := by
  intro x y h
  apply doubleSite_injective
  funext i
  exact add_right_cancel (congrFun h i)

theorem embed_next (y : Site 4 n) (v : BlockVertex) (μ : Fin 4) (h : (v μ).val < 2) :
    embed y (Cell.next v μ) = embed y v + step μ := by
  funext i
  simp only [embed, Cell.next_apply, Pi.add_apply, step]
  by_cases hi : μ = i
  · subst i
    rw [if_pos rfl, if_pos rfl, Fin.val_add_one_of_lt' (by omega)]
    push_cast
    ring
  · simp [hi, Ne.symm hi]

/-- Origin of the direction-μ edge along the ordered path from the even anchor.
The same path is used by additive and group-valued gauge fixing. -/
def pathSite (x : Site 4 (doubleIndex n)) (μ : Fin 4) : Site 4 (doubleIndex n) :=
  fun i => x i - (parity x i).val +
    if i < μ then ((parity x i).val : ZMod (doubleIndex n + 3)) else 0

theorem parity_embed_eq_one (y : Site 4 n) (v : BlockVertex) (μ : Fin 4) :
    parity (embed y v) μ = 1 ↔ v μ = 1 := by
  have hv := (v μ).isLt
  rw [Fin.ext_iff, Fin.ext_iff, parity_embed]
  norm_num
  omega

theorem pathSite_embed (y : Site 4 n) (v : BlockVertex) (μ : Fin 4) :
    pathSite (embed y v) μ = embed y (Cell.pathOrigin v μ) := by
  funext i
  have hbit (i : Fin 4) : parity (embed y v) i =
      ⟨(v i).val % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext (parity_embed y v i)
  simp only [pathSite, hbit, embed, Cell.pathOrigin_apply]
  by_cases hi : i < μ
  · simp [hi]
  · simp only [hi, ↓reduceIte, add_zero]
    generalize v i = a
    fin_cases a <;> norm_num [Fin.ext_iff]

/-- Coordinate-path gauge potential, based at the even corner of each cell. -/
def gaugePotential {V : Type*} [AddCommMonoid V]
    (A : Link 4 (doubleIndex n) → V) (x : Site 4 (doubleIndex n)) : V :=
  ∑ μ : Fin 4, if parity x μ = 1 then A (pathSite x μ, μ) else 0

/-- The global gauge agrees on cell faces with the local coordinate path. -/
theorem gaugePotential_embed {V : Type*} [AddCommMonoid V] (A : Link 4 (doubleIndex n) → V)
    (y : Site 4 n) (v : BlockVertex) :
    gaugePotential A (embed y v) = Cell.potential (fun w μ => A (embed y w, μ)) v := by
  simp only [gaugePotential, Cell.potential, parity_embed_eq_one, pathSite_embed]

@[simp] theorem gaugePotential_doubleSite {V : Type*} [AddCommMonoid V]
    (A : Link 4 (doubleIndex n) → V) (y : Site 4 n) :
    gaugePotential A (doubleSite y) = 0 := by
  have he : embed y Cell.zero = doubleSite y := by ext i; fin_cases i <;> simp [embed, Cell.zero, doubleSite]
  rw [← he, gaugePotential_embed]
  simp [Cell.potential, Cell.zero, Fin.sum_univ_four]

theorem gaugePotential_fiberGauge (A : Link 4 (doubleIndex n) → ℝ) :
    FiberGauge n (gaugePotential A) := by
  rw [FiberGauge, linearBlock_gradient]
  funext l
  change gaugePotential A (doubleSite (l.1 + step l.2)) - gaugePotential A (doubleSite l.1) = 0
  rw [gaugePotential_doubleSite, gaugePotential_doubleSite, sub_self]


/-- Maxwell action without the conventional coefficient beta/2. -/
def curlEnergy (A : Link 4 (doubleIndex n) → ℝ) : ℝ :=
  ∑ p : Plaquette 4 (doubleIndex n), (curl A p) ^ 2

theorem curlEnergy_nonneg (A : Link 4 (doubleIndex n) → ℝ) : 0 ≤ curlEnergy A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def cellField (A : Link 4 (doubleIndex n) → ℝ) (y : Site 4 n) : Cell.Field :=
  fun v μ => A (embed y v, μ)

theorem cellField_curl (A : Link 4 (doubleIndex n) → ℝ) (y : Site 4 n)
    (v : BlockVertex) (μ ν : Fin 4) (hμ : (v μ).val < 2) (hν : (v ν).val < 2) :
    Cell.curl (cellField A y) v μ ν = curlAt A (embed y v) μ ν := by
  simp only [Cell.curl, cellField, curlAt, embed_next y v μ hμ, embed_next y v ν hν]

theorem cellField_block (A : Link 4 (doubleIndex n) → ℝ) (y : Site 4 n) (μ : Fin 4) :
    Cell.block (cellField A y) μ = linearBlock A (y, μ) := by
  have hz : embed y Cell.zero = doubleSite y := by
    ext i; fin_cases i <;> simp [embed, Cell.zero, doubleSite]
  have hlt : (Cell.zero μ).val < 2 := by fin_cases μ <;> decide
  simp only [Cell.block, cellField, embed_next y Cell.zero μ hlt, hz, linearBlock,
    blockEdge_zero, blockEdge_one]

theorem gaugeResidual_cell (A : Link 4 (doubleIndex n) → ℝ) (hQ : linearBlock A = 0)
    (y : Site 4 n) (b : Cell.Corner) (μ : Fin 4) :
    A (embed y (Cell.corner b), μ) - gradient (gaugePotential A) (embed y (Cell.corner b), μ) =
      ∑ ν : Fin 4, ∑ j : Fin 2, Cell.term (cellField A y) b μ ν j := by
  have hlt : (Cell.corner b μ).val < 2 := by rw [Cell.corner_apply]; exact (b μ).isLt
  have h := Cell.path_identity (cellField A y) b μ
  rw [cellField_block, show linearBlock A (y, μ) = 0 from congrFun hQ (y, μ)] at h
  simp only [gradient, ← embed_next y (Cell.corner b) μ hlt, gaugePotential_embed]
  have hf : cellField A y = (fun v μ => A (embed y v, μ)) := rfl
  rw [hf] at h ⊢
  simpa only [ite_self, zero_add] using h

theorem pathPrefix_lt_two (b : Cell.Corner) (ν i : Fin 4) :
    (Cell.pathPrefix b ν i).val < 2 := by
  rw [Cell.pathPrefix_apply]
  split_ifs
  · rw [Cell.corner_apply]; exact (b i).isLt
  · decide

theorem shiftedPrefix_lt_two (b : Cell.Corner) (ν μ i : Fin 4) (j : Fin 2) :
    (Cell.shiftedPrefix b ν μ j i).val < 2 := by
  rw [Cell.shiftedPrefix_apply]
  split_ifs
  · exact j.isLt
  · exact pathPrefix_lt_two b ν i

/-- A fixed translated local face appears at most once per coarse cell index. -/
theorem sum_cellCurl_sq_le (A : Link 4 (doubleIndex n) → ℝ) (v : BlockVertex)
    (μ ν : Fin 4) (hμν : μ < ν) (hμ : (v μ).val < 2) (hν : (v ν).val < 2) :
    (∑ y : Site 4 n, (Cell.curl (cellField A y) v μ ν)^2) ≤ curlEnergy A := by
  simp_rw [cellField_curl A _ v μ ν hμ hν]
  let e : Site 4 n → Plaquette 4 (doubleIndex n) := fun y => (embed y v, ⟨(μ, ν), hμν⟩)
  apply Finset.sum_le_sum_of_injOn e
  · intro x _ y _ h
    exact embed_injective v (congrArg Prod.fst h)
  · exact Finset.subset_univ _
  · intro y _
    exact le_rfl
  · intro p _ _
    exact sq_nonneg _

theorem sum_term_sq_le (A : Link 4 (doubleIndex n) → ℝ)
    (b : Cell.Corner) (μ ν : Fin 4) (j : Fin 2) :
    (∑ y : Site 4 n, (Cell.term (cellField A y) b μ ν j)^2) ≤ curlEnergy A := by
  unfold Cell.term
  split_ifs with hb hμν hj hνμ
  · simpa using curlEnergy_nonneg A
  · simp only [neg_sq]
    exact sum_cellCurl_sq_le A _ μ ν hμν (pathPrefix_lt_two b ν μ) (pathPrefix_lt_two b ν ν)
  · simpa using curlEnergy_nonneg A
  · exact sum_cellCurl_sq_le A _ ν μ hνμ.1
      (shiftedPrefix_lt_two b ν μ ν j) (shiftedPrefix_lt_two b ν μ μ j)
  · simpa using curlEnergy_nonneg A

/-- Cauchy--Schwarz pays only the eight slots in the finite Stokes identity. -/
theorem gaugeResidual_sq_le (A : Link 4 (doubleIndex n) → ℝ) (hQ : linearBlock A = 0)
    (y : Site 4 n) (b : Cell.Corner) (μ : Fin 4) :
    (A (embed y (Cell.corner b), μ) - gradient (gaugePotential A) (embed y (Cell.corner b), μ))^2 ≤
      8 * ∑ ν : Fin 4, ∑ j : Fin 2, (Cell.term (cellField A y) b μ ν j)^2 := by
  rw [gaugeResidual_cell A hQ]
  simpa only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, show (4:ℝ)*2=8 by norm_num] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin 4 × Fin 2 => Cell.term (cellField A y) b μ p.1 p.2))

theorem sum_gaugeResidual_cell_sq_le (A : Link 4 (doubleIndex n) → ℝ)
    (hQ : linearBlock A = 0) (b : Cell.Corner) (μ : Fin 4) :
    (∑ y : Site 4 n,
      (A (embed y (Cell.corner b), μ) - gradient (gaugePotential A) (embed y (Cell.corner b), μ))^2) ≤
      64 * curlEnergy A := by
  calc
    _ ≤ ∑ y : Site 4 n, 8 * ∑ ν : Fin 4, ∑ j : Fin 2,
        (Cell.term (cellField A y) b μ ν j)^2 :=
      Finset.sum_le_sum fun y _ => gaugeResidual_sq_le A hQ y b μ
    _ = 8 * ∑ ν : Fin 4, ∑ j : Fin 2, ∑ y : Site 4 n,
        (Cell.term (cellField A y) b μ ν j)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro ν _
      rw [Finset.sum_comm]
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2, curlEnergy A := by
      gcongr with ν _ j _
      exact sum_term_sq_le A b μ ν j
    _ = 64 * curlEnergy A := by simp; ring

/-- A constructive volume-independent gauge estimate for the actual block fiber.
The constant 4096 is conservative: eight Stokes slots, eight faces per link,
and 64 parity/direction choices. -/
theorem gaugeResidual_energy_le (A : Link 4 (doubleIndex n) → ℝ) (hQ : linearBlock A = 0) :
    (∑ l : Link 4 (doubleIndex n), (A l - gradient (gaugePotential A) l)^2) ≤
      4096 * curlEnergy A := by
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type, siteEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : Cell.Corner, ∑ μ : Fin 4, ∑ y : Site 4 n,
        (A (embed y (Cell.corner b), μ) - gradient (gaugePotential A) (embed y (Cell.corner b), μ))^2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ _b : Cell.Corner, ∑ _μ : Fin 4, 64 * curlEnergy A := by
      gcongr with b _ μ _
      exact sum_gaugeResidual_cell_sq_le A hQ b μ
    _ = 4096 * curlEnergy A := by norm_num [Fintype.card_fun]; ring


abbrev LinkSpace (n : ℕ) := EuclideanSpace ℝ (Link 4 (doubleIndex n))
abbrev SiteSpace (n : ℕ) := EuclideanSpace ℝ (Site 4 (doubleIndex n))
abbrev CurlSpace (n : ℕ) := EuclideanSpace ℝ (Plaquette 4 (doubleIndex n))

def blockLinearMap (n : ℕ) : LinkSpace n →ₗ[ℝ] EuclideanSpace ℝ (Link 4 n) where
  toFun A := WithLp.toLp 2 (linearBlock A)
  map_add' A B := by ext l; simp [linearBlock, add_assoc, add_left_comm, add_comm]
  map_smul' r A := by ext l; simp [linearBlock, mul_add]

def gradientLinearMap (n : ℕ) : SiteSpace n →ₗ[ℝ] LinkSpace n where
  toFun φ := WithLp.toLp 2 (gradient φ)
  map_add' φ ψ := by ext l; simp [gradient]; ring
  map_smul' r φ := by ext l; simp [gradient, mul_sub]

def curlLinearMap (n : ℕ) : LinkSpace n →ₗ[ℝ] CurlSpace n where
  toFun A := WithLp.toLp 2 (curl A)
  map_add' A B := by ext p; simp [curl, curlAt]; ring
  map_smul' r A := by ext p; simp [curl, curlAt, mul_sub, mul_add]

/-- All gradients preserving the coarse field, rather than all gradients. -/
def gaugeSubspace (n : ℕ) : Submodule ℝ (LinkSpace n) :=
  (gradientLinearMap n).range ⊓ (blockLinearMap n).ker

theorem gradient_mem_gaugeSubspace (φ : Site 4 (doubleIndex n) → ℝ) (hφ : FiberGauge n φ) :
    WithLp.toLp 2 (gradient φ) ∈ gaugeSubspace n := by
  constructor
  · exact ⟨WithLp.toLp 2 φ, rfl⟩
  · change WithLp.toLp 2 (linearBlock (gradient φ)) = 0
    rw [show linearBlock (gradient φ) = 0 from hφ]
    rfl

theorem mem_gaugeSubspace_iff (v : LinkSpace n) :
    v ∈ gaugeSubspace n ↔ ∃ φ : Site 4 (doubleIndex n) → ℝ,
      FiberGauge n φ ∧ v = WithLp.toLp 2 (gradient φ) := by
  constructor
  · rintro ⟨⟨φ, hφ⟩, hQ⟩
    refine ⟨φ, ?_, hφ.symm⟩
    change FiberGauge n (fun x => φ x)
    rw [FiberGauge]
    have hz : blockLinearMap n v = 0 := hQ
    rw [← hφ] at hz
    exact congrArg (WithLp.ofLp) hz
  · rintro ⟨φ, hφ, rfl⟩
    exact gradient_mem_gaugeSubspace φ hφ

/-- The physical part of the eliminated sector, in ordinary fine-link L2. -/
def physicalSubspace (n : ℕ) : Submodule ℝ (LinkSpace n) :=
  (blockLinearMap n).ker ⊓ (gaugeSubspace n)ᗮ

theorem norm_curl_sq (A : LinkSpace n) : ‖curlLinearMap n A‖^2 = curlEnergy A := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The gauge-quotient gap; its positive constant is chosen before n. -/
theorem uniform_fluctuation_gap (A : Link 4 (doubleIndex n) → ℝ) (hQ : linearBlock A = 0) :
    (1 / 4096 : ℝ) * (Metric.infDist (WithLp.toLp 2 A) (gaugeSubspace n : Set (LinkSpace n)))^2 ≤
      curlEnergy A := by
  let g : LinkSpace n := WithLp.toLp 2 (gradient (gaugePotential A))
  have hg : g ∈ gaugeSubspace n :=
    gradient_mem_gaugeSubspace _ (gaugePotential_fiberGauge A)
  have hd : Metric.infDist (WithLp.toLp 2 A) (gaugeSubspace n : Set (LinkSpace n)) ≤
      ‖WithLp.toLp 2 A - g‖ := by
    simpa only [dist_eq_norm] using (Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 A) hg)
  have hs := (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).2 hd
  have hn : ‖WithLp.toLp 2 A - g‖^2 =
      ∑ l : Link 4 (doubleIndex n), (A l - gradient (gaugePotential A) l)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hn] at hs
  have he := gaugeResidual_energy_le A hQ
  nlinarith

/-- On the orthogonal physical sector the quotient distance is the full norm. -/
theorem physical_energy_bound (A : physicalSubspace n) :
    ‖A‖^2 ≤ 4096 * curlEnergy (A : LinkSpace n) := by
  let g : LinkSpace n := WithLp.toLp 2 (gradient (gaugePotential (A : LinkSpace n)))
  have hg : g ∈ gaugeSubspace n :=
    gradient_mem_gaugeSubspace _ (gaugePotential_fiberGauge (A : LinkSpace n))
  have hi : inner ℝ (A : LinkSpace n) g = 0 :=
    Submodule.inner_left_of_mem_orthogonal hg A.property.2
  have hQ : linearBlock (A : LinkSpace n) = 0 :=
    congrArg WithLp.ofLp A.property.1
  have he := gaugeResidual_energy_le (A : LinkSpace n) hQ
  have hn : ‖(A : LinkSpace n) - g‖^2 =
      ∑ l : Link 4 (doubleIndex n), ((A : LinkSpace n) l - gradient (gaugePotential (A : LinkSpace n)) l)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← hn, norm_sub_sq_real, hi] at he
  have hg0 := sq_nonneg ‖g‖
  change ‖(A : LinkSpace n)‖^2 ≤ _
  nlinarith

/-! ## Actual SU(2) quadratic response -/

/-- The ordinary, unnormalized Hilbert--Schmidt square. -/
def matrixSquare (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖^2

theorem potential_eq_matrixSquare (U : SU2) :
    SU2WilsonBlockIntegration.potential U = (1/4:ℝ) * matrixSquare (U.val - 1) := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.property)
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hu
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Matrix.one_apply, ite_true, Complex.one_re] at h0 h1
  simp [SU2WilsonBlockIntegration.potential, specialUnitaryWilsonPotential, matrixSquare,
    Matrix.trace, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, Matrix.sub_apply,
    Matrix.one_apply, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- Unitarity forces every derivative at the identity to be anti-Hermitian. -/
theorem tangent_star_eq_neg {U : ℝ → SU2} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hzero : U 0 = 1) (h : HasDerivAt (fun t => (U t).val) A 0) : star A = -A := by
  have hp := hasDerivAt_matrix_mul h h.star
  have hc : (fun t => (U t).val * star (U t).val) = (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext t
    exact Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup (U t).property)
  rw [hc] at hp
  have he := hp.unique (hasDerivAt_const_matrix 1 0)
  simp only [hzero, Submonoid.coe_one, star_one, mul_one, one_mul] at he
  exact eq_neg_of_add_eq_zero_right he

theorem hasDerivAt_holonomy_identity (U : ℝ → Link d n → SU2)
    (A : Link d n → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0) (p : Plaquette d n) :
    HasDerivAt (fun t => (holonomy (fun i => U t (linkAt p i))).val) (curl A p) 0 := by
  have h01 := hasDerivAt_matrix_mul (hderiv (linkAt p 0)) (hderiv (linkAt p 1))
  have h012 := hasDerivAt_matrix_mul h01 (hderiv (linkAt p 2)).star
  have h0123 := hasDerivAt_matrix_mul h012 (hderiv (linkAt p 3)).star
  simpa [holonomy, Submonoid.coe_mul, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, hzero,
    Submonoid.coe_one, star_one, mul_one, one_mul,
    tangent_star_eq_neg (hzero _) (hderiv _), curl, curlAt, linkAt, sub_eq_add_neg] using h0123

/-- The genuine Wilson leading term, with its normalization and no linear term. -/
theorem tendsto_potential_quadratic {U : ℝ → SU2} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hzero : U 0 = 1) (h : HasDerivAt (fun t => (U t).val) A 0) :
    Tendsto (fun t => SU2WilsonBlockIntegration.potential (U t) / t^2) (𝓝[≠] 0)
      (𝓝 ((1/4:ℝ) * matrixSquare A)) := by
  have hs := h.tendsto_slope_zero
  simp only [zero_add, hzero, Submonoid.coe_one] at hs
  have hc : Continuous matrixSquare := by unfold matrixSquare; fun_prop
  have hl := (hc.tendsto A).comp hs
  have he (t : ℝ) : matrixSquare (t⁻¹ • ((U t).val - 1)) = matrixSquare ((U t).val - 1) / t^2 := by
    simp only [matrixSquare, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inv_pow]
    norm_num only [Fin.sum_univ_two, div_eq_mul_inv]
    ring!
  have hm := (tendsto_const_nhds (x := (1/4:ℝ))).mul hl
  convert hm using 1
  funext t
  change SU2WilsonBlockIntegration.potential (U t) / t^2 =
    (1/4:ℝ) * matrixSquare (t⁻¹ • ((U t).val - 1))
  rw [he t, potential_eq_matrixSquare]
  ring

/-- The Pauli normalization A=i(a_1 sigma_1+a_2 sigma_2+a_3 sigma_3). -/
def pauliTangent (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * a 2, a 1 + Complex.I * a 0;
    -a 1 + Complex.I * a 0, -Complex.I * a 2]

theorem matrixSquare_pauliTangent (a : Fin 3 → ℝ) :
    matrixSquare (pauliTangent a) = 2 * ∑ i : Fin 3, (a i)^2 := by
  simp [matrixSquare, pauliTangent, Fin.sum_univ_two, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring


/-- Gauge motion of the actual group-valued links has the expected linearization. -/
theorem hasDerivAt_gaugeAct_identity (U : ℝ → Link d n → SU2)
    (g : ℝ → Site d n → SU2)
    (A : Link d n → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Site d n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ l, U 0 l = 1) (hg : ∀ x, g 0 x = 1)
    (hdU : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (hdg : ∀ x, HasDerivAt (fun t => (g t x).val) (B x) 0) (l : Link d n) :
    HasDerivAt (fun t => (WilsonDyadicGeometry.gaugeAct (g t) (U t) l).val)
      (A l - gradient B l) 0 := by
  have h := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hdg l.1) (hdU l))
    (hdg (l.1 + step l.2)).star
  have hd : HasDerivAt (fun t => (WilsonDyadicGeometry.gaugeAct (g t) (U t) l).val)
      (B l.1 + A l - B (l.1 + step l.2)) 0 := by
    simpa [WilsonDyadicGeometry.gaugeAct, ← Matrix.star_eq_inv, Submonoid.coe_mul,
      Matrix.specialUnitaryGroup.coe_star, hU, hg,
      tangent_star_eq_neg (hg _) (hdg _), sub_eq_add_neg] using h
  convert hd using 1
  unfold gradient
  abel

theorem curl_pauliTangent (A : Link d n → Fin 3 → ℝ) (p : Plaquette d n) :
    curl (fun l => pauliTangent (A l)) p = pauliTangent (fun i => curl (fun l => A l i) p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curl, curlAt, pauliTangent] <;> ring

/-- Three-color Maxwell action is exactly the leading Wilson plaquette term. -/
theorem tendsto_wilsonPlaquette_quadratic (U : ℝ → Link d n → SU2)
    (A : Link d n → Fin 3 → ℝ) (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (pauliTangent (A l)) 0)
    (p : Plaquette d n) :
    Tendsto (fun t => SU2WilsonBlockIntegration.potential
      (holonomy (fun i => U t (linkAt p i))) / t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ) * ∑ i : Fin 3, (curl (fun l => A l i) p)^2)) := by
  have h := tendsto_potential_quadratic
    (show holonomy (fun i => U 0 (linkAt p i)) = 1 by simp [holonomy, hzero])
    (hasDerivAt_holonomy_identity U (fun l => pauliTangent (A l)) hzero hderiv p)
  rw [curl_pauliTangent, matrixSquare_pauliTangent] at h
  convert h using 1 <;> ring

/-- The same coercivity constant applies to every finite number of colors. -/
theorem color_gaugeResidual_energy_le {ι : Type*} [Fintype ι]
    (A : ι → Link 4 (doubleIndex n) → ℝ) (hQ : ∀ i, linearBlock (A i) = 0) :
    (∑ i : ι, ∑ l : Link 4 (doubleIndex n),
      (A i l - gradient (gaugePotential (A i)) l)^2) ≤ 4096 * ∑ i : ι, curlEnergy (A i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => gaugeResidual_energy_le (A i) (hQ i)

/-- A concrete eliminated fluctuation with nonzero curvature. -/
def transverseField (n : ℕ) : Link 4 (doubleIndex n) → ℝ :=
  fun l => if l.2 = 0 then (parity l.1 1).val else 0

theorem transverseField_eliminated (n : ℕ) : linearBlock (transverseField n) = 0 := by
  funext l
  by_cases h : l.2 = 0
  · simp [linearBlock, transverseField, h, parity, doubleSite, step, val_doubleCoordinate,
      Nat.mul_mod]
  · simp [linearBlock, transverseField, h]

theorem transverseField_curl (n : ℕ) : curlAt (transverseField n) 0 0 1 = -1 := by
  have hL : 1 < doubleIndex n + 3 := by dsimp [doubleIndex]; omega
  simp [curlAt, transverseField, parity, step, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hL]

theorem transverseField_not_gauge (n : ℕ) :
    WithLp.toLp 2 (transverseField n) ∉ gaugeSubspace n := by
  intro h
  obtain ⟨φ, _, hφ⟩ := (mem_gaugeSubspace_iff _).1 h
  have he : transverseField n = gradient φ := congrArg WithLp.ofLp hφ
  have hc := transverseField_curl n
  rw [he, curlAt_gradient] at hc
  norm_num at hc


/-- The orthogonal physical fiber itself contains a nonzero vector at every volume. -/
theorem physicalSubspace_nontrivial (n : ℕ) : Nontrivial (physicalSubspace n) := by
  let a : LinkSpace n := WithLp.toLp 2 (transverseField n)
  let g := (gaugeSubspace n).starProjection a
  have hg : g ∈ gaugeSubspace n := (gaugeSubspace n).starProjection_apply_mem a
  have ha : a ∈ (blockLinearMap n).ker := by
    change WithLp.toLp 2 (linearBlock (transverseField n)) = 0
    rw [transverseField_eliminated]
    rfl
  have hv : a - g ∈ physicalSubspace n :=
    ⟨(blockLinearMap n).ker.sub_mem ha hg.2,
      Submodule.sub_starProjection_mem_orthogonal a⟩
  have hn : (⟨a-g, hv⟩ : physicalSubspace n) ≠ 0 := by
    intro h
    have he : a - g = 0 := congrArg Subtype.val h
    have hag : a = g := sub_eq_zero.mp he
    apply transverseField_not_gauge n
    change a ∈ gaugeSubspace n
    rw [hag]
    exact hg
  exact ⟨⟨⟨a-g,hv⟩, 0, hn⟩⟩

/-! ## Normalized quadratic fluctuation covariance -/

namespace Gaussian
open MeasureTheory _root_.ProbabilityTheory

/-- Curl restricted to the physical integration fiber. -/
def physicalCurl (n : ℕ) : physicalSubspace n →L[ℝ] CurlSpace n :=
  (curlLinearMap n).toContinuousLinearMap.comp (physicalSubspace n).subtypeL

/-- The Maxwell precision before multiplication by beta. -/
def precision (n : ℕ) : physicalSubspace n →L[ℝ] physicalSubspace n :=
  (physicalCurl n).adjoint.comp (physicalCurl n)

theorem precision_symmetric (n : ℕ) : (precision n).toLinearMap.IsSymmetric := by
  intro A B
  change inner ℝ ((physicalCurl n).adjoint (physicalCurl n A)) B =
    inner ℝ A ((physicalCurl n).adjoint (physicalCurl n B))
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem inner_precision (A : physicalSubspace n) :
    inner ℝ A (precision n A) = curlEnergy (A : LinkSpace n) := by
  change inner ℝ A ((physicalCurl n).adjoint (physicalCurl n A)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact norm_curl_sq (A : LinkSpace n)

abbrev Mode (n : ℕ) := Fin (Module.finrank ℝ (physicalSubspace n))

def eigenvalue (n : ℕ) : Mode n → ℝ := (precision_symmetric n).eigenvalues rfl

def eigenbasis (n : ℕ) : OrthonormalBasis (Mode n) ℝ (physicalSubspace n) :=
  (precision_symmetric n).eigenvectorBasis rfl

theorem eigenvalue_lower (n : ℕ) (i : Mode n) : (1/4096:ℝ) ≤ eigenvalue n i := by
  have he := physical_energy_bound (eigenbasis n i)
  rw [← inner_precision, show precision n (eigenbasis n i) =
      eigenvalue n i • eigenbasis n i from
      (precision_symmetric n).apply_eigenvectorBasis rfl i,
    real_inner_smul_right (eigenbasis n i) (eigenbasis n i) (eigenvalue n i),
    real_inner_self_eq_norm_sq, (eigenbasis n).norm_eq_one] at he
  norm_num at he
  linarith

theorem eigenvalue_pos (n : ℕ) (i : Mode n) : 0 < eigenvalue n i :=
  lt_of_lt_of_le (by norm_num) (eigenvalue_lower n i)

/-- Inverse precision in the actual physical eigenbasis. -/
def covarianceMatrix (n : ℕ) (β : ℝ) : Matrix (Mode n) (Mode n) ℝ :=
  Matrix.diagonal (fun i => (β * eigenvalue n i)⁻¹)

theorem covarianceMatrix_posSemidef {β : ℝ} (hβ : 0 < β) :
    (covarianceMatrix n β).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact inv_nonneg.mpr (mul_pos hβ (eigenvalue_pos n i)).le

/-- Normalized centered quadratic fluctuation law on the block fiber modulo gauge.
For beta > 0 it has precision beta times curl-adjoint-curl. This definition does not
condition an unnormalized massless measure on an event of probability zero. -/
def law (n : ℕ) (β : ℝ) : Measure (physicalSubspace n) :=
  (multivariateGaussian 0 (covarianceMatrix n β)).map (eigenbasis n).repr.symm

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (law n β) := by
  unfold law
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance (n : ℕ) (β : ℝ) : IsGaussian (law n β) := by
  change IsGaussian ((multivariateGaussian 0 (covarianceMatrix n β)).map
    ((eigenbasis n).repr.symm : EuclideanSpace ℝ (Mode n) →L[ℝ] physicalSubspace n))
  infer_instance

theorem covariance_eq {β : ℝ} (hβ : 0 < β) (u v : physicalSubspace n) :
    ProbabilityTheory.covariance (fun A => inner ℝ u A) (fun A => inner ℝ v A) (law n β) =
      ∑ i : Mode n, (eigenbasis n).repr u i * (eigenbasis n).repr v i / (β * eigenvalue n i) := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  change covarianceBilin ((multivariateGaussian 0 (covarianceMatrix n β)).map
    ((eigenbasis n).repr.symm : EuclideanSpace ℝ (Mode n) →L[ℝ] physicalSubspace n)) u v = _
  rw [covarianceBilin_map IsGaussian.memLp_two_id, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, covarianceBilin_multivariateGaussian (covarianceMatrix_posSemidef hβ)]
  simp only [covarianceMatrix, Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv]
  ring!

/-- Uniform covariance-operator bound in fine-link L2 normalization. -/
theorem variance_le {β : ℝ} (hβ : 0 < β) (u : physicalSubspace n) :
    ProbabilityTheory.variance (fun A => inner ℝ u A) (law n β) ≤ (4096 / β) * ‖u‖^2 := by
  rw [← covariance_self (by fun_prop), covariance_eq hβ]
  have hinv (i : Mode n) : (β * eigenvalue n i)⁻¹ ≤ 4096 / β := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (mul_pos hβ (eigenvalue_pos n i)) hβ).2
    have hi := eigenvalue_lower n i
    have hm := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 4096 * eigenvalue n i by linarith) hβ.le
    nlinarith
  calc
    _ ≤ ∑ i : Mode n, (4096 / β) * ((eigenbasis n).repr u i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [div_eq_mul_inv, pow_two, mul_comm] using
        mul_le_mul_of_nonneg_left (hinv i) (sq_nonneg ((eigenbasis n).repr u i))
    _ = (4096 / β) * ‖u‖^2 := by
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, (eigenbasis n).repr.norm_map]

/-- Every nonzero physical test has positive quadratic variance. -/
theorem variance_pos {β : ℝ} (hβ : 0 < β) {u : physicalSubspace n} (hu : u ≠ 0) :
    0 < ProbabilityTheory.variance (fun A => inner ℝ u A) (law n β) := by
  rw [← covariance_self (by fun_prop), covariance_eq hβ]
  have hx : ∃ i : Mode n, (eigenbasis n).repr u i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    apply (eigenbasis n).repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hx
  apply Finset.sum_pos'
  · intro j _
    exact div_nonneg (mul_self_nonneg _) (mul_pos hβ (eigenvalue_pos n j)).le
  · exact ⟨i, Finset.mem_univ _, div_pos (mul_self_pos.mpr hi) (mul_pos hβ (eigenvalue_pos n i))⟩

/-- The covariance is the inverse of beta times the physical Maxwell precision. -/
theorem covariance_precision {β : ℝ} (hβ : 0 < β) (u v : physicalSubspace n) :
    ProbabilityTheory.covariance (fun A => inner ℝ (β • precision n u) A)
      (fun A => inner ℝ v A) (law n β) = inner ℝ u v := by
  rw [covariance_eq hβ, ← (eigenbasis n).repr.inner_map_map u v]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_smul, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (eigenbasis n).repr (precision n u) i =
      eigenvalue n i * (eigenbasis n).repr u i :=
    (precision_symmetric n).eigenvectorBasis_apply_self_apply rfl u i
  rw [hi]
  field_simp [ne_of_gt hβ, ne_of_gt (eigenvalue_pos n i)]


/-- Test vector for one actual lattice curvature component. -/
def curvatureVector (n : ℕ) (p : Plaquette 4 (doubleIndex n)) : physicalSubspace n :=
  (physicalCurl n).adjoint (EuclideanSpace.basisFun _ ℝ p)

theorem curvatureVector_inner (p : Plaquette 4 (doubleIndex n)) (A : physicalSubspace n) :
    inner ℝ (curvatureVector n p) A = curl (A : LinkSpace n) p := by
  rw [curvatureVector, ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.basisFun_inner]
  rfl

theorem abs_curvature_le (p : Plaquette 4 (doubleIndex n)) (A : physicalSubspace n) :
    |curl (A : LinkSpace n) p| ≤ 4 * ‖A‖ := by
  have h (l : Link 4 (doubleIndex n)) : |(A : LinkSpace n) l| ≤ ‖A‖ := by
    exact_mod_cast PiLp.norm_apply_le (A : LinkSpace n) l
  unfold curl curlAt
  have h1 := abs_add_le ((A : LinkSpace n) (p.1, p.2.1.1))
    ((A : LinkSpace n) (p.1 + step p.2.1.1, p.2.1.2))
  have h2 := norm_sub_le ((A : LinkSpace n) (p.1, p.2.1.1) +
    (A : LinkSpace n) (p.1 + step p.2.1.1, p.2.1.2))
    ((A : LinkSpace n) (p.1 + step p.2.1.2, p.2.1.1))
  have h3 := norm_sub_le ((A : LinkSpace n) (p.1, p.2.1.1) +
    (A : LinkSpace n) (p.1 + step p.2.1.1, p.2.1.2) -
    (A : LinkSpace n) (p.1 + step p.2.1.2, p.2.1.1)) ((A : LinkSpace n) (p.1, p.2.1.2))
  simp only [Real.norm_eq_abs] at h2 h3
  linarith [h (p.1, p.2.1.1), h (p.1 + step p.2.1.1, p.2.1.2),
    h (p.1 + step p.2.1.2, p.2.1.1), h (p.1, p.2.1.2)]

theorem norm_curvatureVector_le (p : Plaquette 4 (doubleIndex n)) : ‖curvatureVector n p‖ ≤ 4 := by
  have h := abs_curvature_le p (curvatureVector n p)
  rw [← curvatureVector_inner, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (curvatureVector n p)]

theorem curvature_covariance_eq {β : ℝ} (hβ : 0 < β) (p q : Plaquette 4 (doubleIndex n)) :
    ProbabilityTheory.covariance (fun A : physicalSubspace n => curl (A : LinkSpace n) p)
      (fun A : physicalSubspace n => curl (A : LinkSpace n) q) (law n β) =
      ∑ i : Mode n, (eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / (β * eigenvalue n i) := by
  simpa only [curvatureVector_inner] using covariance_eq hβ (curvatureVector n p) (curvatureVector n q)

/-- A conservative volume-independent bound for a local field-strength mark. -/
theorem curvature_variance_le {β : ℝ} (hβ : 0 < β) (p : Plaquette 4 (doubleIndex n)) :
    ProbabilityTheory.variance (fun A : physicalSubspace n => curl (A : LinkSpace n) p) (law n β) ≤
      65536 / β := by
  have h := variance_le hβ (curvatureVector n p)
  simp only [curvatureVector_inner] at h
  have hn := norm_curvatureVector_le p
  have hs : ‖curvatureVector n p‖^2 ≤ 16 := by nlinarith [norm_nonneg (curvatureVector n p)]
  calc
    _ ≤ (4096 / β) * ‖curvatureVector n p‖^2 := h
    _ ≤ (4096 / β) * 16 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 65536 / β := by ring

end Gaussian


/-! ## Spatial decay of the actual Gaussian curvature covariance

The finite-range operator `curl P curl*`, with `P` the local projection onto
`ker Q`, agrees with `physicalCurl physicalCurl*`. On its nonzero spectral
subspace the eigenvalues lie in `[1/4096, 256]`. Powers of `1 - T/256`
have finite propagation and a geometric error bound. This gives decay in
the periodic circle sup metric, including seams and contact terms.
-/

namespace Spatial

def pairProject (n : ℕ) (A : LinkSpace n) : LinkSpace n :=
  WithLp.toLp 2 (fun l => match (blockIndexEquiv 4 n).symm l with
    | .inl (.inl i) => (A (blockEdge i 0) - A (blockEdge i 1))/2
    | .inl (.inr i) => (A (blockEdge i 1) - A (blockEdge i 0))/2
    | .inr i => A i.val)

@[simp] theorem pairProject_first (A : LinkSpace n) (i : Link 4 n) :
    pairProject n A (blockEdge i 0) = (A (blockEdge i 0)-A (blockEdge i 1))/2 := by
  change pairProject n A (blockIndexEquiv 4 n (.inl (.inl i))) = _
  simp only [pairProject, Equiv.symm_apply_apply]

@[simp] theorem pairProject_second (A : LinkSpace n) (i : Link 4 n) :
    pairProject n A (blockEdge i 1) = (A (blockEdge i 1)-A (blockEdge i 0))/2 := by
  change pairProject n A (blockIndexEquiv 4 n (.inl (.inr i))) = _
  simp only [pairProject, Equiv.symm_apply_apply]

@[simp] theorem pairProject_unused (A : LinkSpace n) (i : UnusedLink 4 n) :
    pairProject n A i.val = A i.val := by
  change pairProject n A (blockIndexEquiv 4 n (.inr i)) = _
  simp only [pairProject, Equiv.symm_apply_apply]

def pairProjection (n : ℕ) : LinkSpace n →L[ℝ] LinkSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun := pairProject n
    map_add' := by
      intro A B
      ext l
      obtain ⟨i, rfl⟩ := (blockIndexEquiv 4 n).surjective l
      rcases i with ((i | i) | i) <;>
        simp only [blockIndexEquiv_first, blockIndexEquiv_second, blockIndexEquiv_unused,
          pairProject_first, pairProject_second, pairProject_unused, PiLp.add_apply] <;> ring
    map_smul' := by
      intro r A
      ext l
      obtain ⟨i, rfl⟩ := (blockIndexEquiv 4 n).surjective l
      rcases i with ((i | i) | i) <;>
        simp only [blockIndexEquiv_first, blockIndexEquiv_second, blockIndexEquiv_unused,
          pairProject_first, pairProject_second, pairProject_unused, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

@[simp] theorem pairProjection_apply (A : LinkSpace n) : pairProjection n A = pairProject n A := rfl

theorem pairProject_ker (A : LinkSpace n) : linearBlock (pairProject n A) = 0 := by
  funext i
  simp only [linearBlock, pairProject_first, pairProject_second, Pi.zero_apply]
  ring

theorem pairProject_fixed (A : LinkSpace n) (hQ : linearBlock A = 0) : pairProject n A = A := by
  ext l
  obtain ⟨i, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases i with ((i | i) | i)
  · have hi := congrFun hQ i
    change A (blockEdge i 0)+A (blockEdge i 1)=0 at hi
    simp only [blockIndexEquiv_first, pairProject_first]
    linarith
  · have hi := congrFun hQ i
    change A (blockEdge i 0)+A (blockEdge i 1)=0 at hi
    simp only [blockIndexEquiv_second, pairProject_second]
    linarith
  · exact pairProject_unused A i

theorem pairProject_symmetric (A B : LinkSpace n) :
    inner ℝ (pairProject n A) B = inner ℝ A (pairProject n B) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← (blockIndexEquiv 4 n).sum_comp, ← (blockIndexEquiv 4 n).sum_comp]
  simp only [Fintype.sum_sum_type, blockIndexEquiv_first, blockIndexEquiv_second,
    blockIndexEquiv_unused, pairProject_first, pairProject_second, pairProject_unused]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring


def fullCurl (n : ℕ) : LinkSpace n →L[ℝ] CurlSpace n :=
  (curlLinearMap n).toContinuousLinearMap

@[simp] theorem fullCurl_apply (A : LinkSpace n) :
    fullCurl n A = curlLinearMap n A := rfl

theorem projected_adjoint_mem (y : CurlSpace n) :
    pairProject n ((fullCurl n).adjoint y) ∈ physicalSubspace n := by
  constructor
  · change WithLp.toLp 2 (linearBlock (pairProject n ((fullCurl n).adjoint y))) = 0
    rw [pairProject_ker]
    rfl
  · apply (Submodule.mem_orthogonal (gaugeSubspace n) _).2
    intro u hu
    rw [← pairProject_symmetric, pairProject_fixed u (congrArg WithLp.ofLp hu.2),
      ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨φ, _, rfl⟩ := (mem_gaugeSubspace_iff u).1 hu
    have hc : fullCurl n (WithLp.toLp 2 (gradient φ)) = 0 := by
      ext p
      exact congrFun (curl_gradient φ) p
    rw [hc, inner_zero_left]

theorem physicalCurl_adjoint_val (y : CurlSpace n) :
    ((Gaussian.physicalCurl n).adjoint y : LinkSpace n) =
      pairProject n ((fullCurl n).adjoint y) := by
  let v : physicalSubspace n := ⟨_, projected_adjoint_mem y⟩
  have he : v = (Gaussian.physicalCurl n).adjoint y := by
    apply ext_inner_right ℝ
    intro A
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (pairProject n ((fullCurl n).adjoint y)) (A : LinkSpace n) = _
    rw [pairProject_symmetric, pairProject_fixed _ (congrArg WithLp.ofLp A.property.1),
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  exact (congrArg Subtype.val he).symm

/-- A local plaquette operator, despite the nonlocal physical gauge projection. -/
def plaquetteOperator (n : ℕ) : CurlSpace n →L[ℝ] CurlSpace n :=
  (fullCurl n).comp ((pairProjection n).comp (fullCurl n).adjoint)

theorem plaquetteOperator_eq (y : CurlSpace n) :
    plaquetteOperator n y = Gaussian.physicalCurl n ((Gaussian.physicalCurl n).adjoint y) := by
  change fullCurl n (pairProject n ((fullCurl n).adjoint y)) = _
  rw [← physicalCurl_adjoint_val]
  rfl


theorem sum_linkAt_sq_le (A : LinkSpace n) (i : Fin 4) :
    ∑ p : Plaquette 4 (doubleIndex n), (A (linkAt p i))^2 ≤ 16 * ‖A‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (univ : Finset (Plaquette 4 (doubleIndex n)))
    (fun p => linkAt p i) (fun p => (A (linkAt p i))^2)]
  apply Finset.sum_le_sum
  intro l _
  have he : (∑ p ∈ univ.filter (fun p : Plaquette 4 (doubleIndex n) => linkAt p i = l),
      (A (linkAt p i))^2) =
      ((univ.filter (fun p : Plaquette 4 (doubleIndex n) => linkAt p i = l)).card : ℝ) * (A l)^2 := by
    calc
      _ = ∑ _p ∈ univ.filter (fun p : Plaquette 4 (doubleIndex n) => linkAt p i = l), (A l)^2 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by simp
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast card_linkAt_fiber_le l i

theorem curl_sq_le (A : LinkSpace n) (p : Plaquette 4 (doubleIndex n)) :
    (curl A p)^2 ≤ 4 * ∑ i : Fin 4, (A (linkAt p i))^2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (A (linkAt p 0) + A (linkAt p 1) - A (linkAt p 2) - A (linkAt p 3))^2 ≤
    4 * ((A (linkAt p 0))^2 + ((A (linkAt p 1))^2 + ((A (linkAt p 2))^2 + (A (linkAt p 3))^2)))
  nlinarith [sq_nonneg (A (linkAt p 0)-A (linkAt p 1)),
    sq_nonneg (A (linkAt p 0)+A (linkAt p 2)),
    sq_nonneg (A (linkAt p 0)+A (linkAt p 3)),
    sq_nonneg (A (linkAt p 1)+A (linkAt p 2)),
    sq_nonneg (A (linkAt p 1)+A (linkAt p 3)),
    sq_nonneg (A (linkAt p 2)-A (linkAt p 3))]

theorem curlEnergy_le (A : LinkSpace n) : curlEnergy A ≤ 256 * ‖A‖^2 := by
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n), 4 * ∑ i : Fin 4, (A (linkAt p i))^2 :=
      Finset.sum_le_sum fun p _ => curl_sq_le A p
    _ = 4 * ∑ i : Fin 4, ∑ p : Plaquette 4 (doubleIndex n), (A (linkAt p i))^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ i : Fin 4, 16 * ‖A‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sum_linkAt_sq_le A i) (by norm_num)
    _ = _ := by simp; ring

theorem eigenvalue_upper (i : Gaussian.Mode n) : Gaussian.eigenvalue n i ≤ 256 := by
  have he := curlEnergy_le (Gaussian.eigenbasis n i : LinkSpace n)
  rw [← Gaussian.inner_precision, show Gaussian.precision n (Gaussian.eigenbasis n i) =
      Gaussian.eigenvalue n i • Gaussian.eigenbasis n i from
      (Gaussian.precision_symmetric n).apply_eigenvectorBasis rfl i,
    real_inner_smul_right (Gaussian.eigenbasis n i) (Gaussian.eigenbasis n i) (Gaussian.eigenvalue n i),
    real_inner_self_eq_norm_sq, (Gaussian.eigenbasis n).norm_eq_one] at he
  have hb : ‖(Gaussian.eigenbasis n i : LinkSpace n)‖ = 1 := (Gaussian.eigenbasis n).norm_eq_one i
  simpa [hb] using he


/-- Base-point separation in the existing periodic circle sup metric. -/
def separation (p q : Plaquette 4 (doubleIndex n)) : ℝ :=
  dist (linkAt p 0) (linkAt q 0)

theorem dist_boundary_le (p : Plaquette 4 (doubleIndex n)) (i j : Fin 4) :
    dist (linkAt p i) (linkAt p j) ≤ 1 := by
  apply le_trans _ (diam_support_le p)
  apply Metric.dist_le_diam_of_mem (support p : Set (Link 4 (doubleIndex n))).toFinite.isBounded
  · exact Finset.mem_image_of_mem _ (mem_univ i)
  · exact Finset.mem_image_of_mem _ (mem_univ j)

theorem pairProject_zero_of_far (A : LinkSpace n) (origin : Link 4 (doubleIndex n)) (r : ℝ)
    (hA : ∀ l, r < dist origin l → A l = 0) (l : Link 4 (doubleIndex n))
    (hl : r + 1 < dist origin l) : pairProject n A l = 0 := by
  obtain ⟨i, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases i with ((i | i) | i)
  · change r+1 < dist origin (blockEdge i 0) at hl
    have hd := dist_triangle origin (blockEdge i 1) (blockEdge i 0)
    have hp := dist_blockEdge_halves_le i
    rw [dist_comm (blockEdge i 0) (blockEdge i 1)] at hp
    simp only [blockIndexEquiv_first, pairProject_first, hA _ (by linarith : r < dist origin (blockEdge i 0)),
      hA _ (by linarith : r < dist origin (blockEdge i 1)), sub_self, zero_div]
  · change r+1 < dist origin (blockEdge i 1) at hl
    have hd := dist_triangle origin (blockEdge i 0) (blockEdge i 1)
    have hp := dist_blockEdge_halves_le i
    simp only [blockIndexEquiv_second, pairProject_second, hA _ (by linarith : r < dist origin (blockEdge i 0)),
      hA _ (by linarith : r < dist origin (blockEdge i 1)), sub_self, zero_div]
  · exact (pairProject_unused A i).trans (hA i.val (by change r+1 < dist origin i.val at hl; linarith))

theorem fullCurl_zero_of_far (A : LinkSpace n) (origin : Link 4 (doubleIndex n)) (r : ℝ)
    (hA : ∀ l, r < dist origin l → A l = 0) (p : Plaquette 4 (doubleIndex n))
    (hp : r+1 < dist origin (linkAt p 0)) : fullCurl n A p = 0 := by
  have h (i : Fin 4) : A (linkAt p i) = 0 := by
    apply hA
    have hd := dist_triangle origin (linkAt p i) (linkAt p 0)
    have hb := dist_boundary_le p i 0
    linarith
  change A (linkAt p 0)+A (linkAt p 1)-A (linkAt p 2)-A (linkAt p 3)=0
  rw [h 0,h 1,h 2,h 3]
  ring

theorem fullCurl_adjoint_zero_of_far (p : Plaquette 4 (doubleIndex n))
    (l : Link 4 (doubleIndex n)) (hl : 1 < dist (linkAt p 0) l) :
    (fullCurl n).adjoint (EuclideanSpace.basisFun _ ℝ p) l = 0 := by
  have he : (fullCurl n).adjoint (EuclideanSpace.basisFun _ ℝ p) l =
      curl (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) p := by
    rw [← EuclideanSpace.basisFun_inner, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm, EuclideanSpace.basisFun_inner]
    rfl
  rw [he]
  have h (i : Fin 4) : (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) (linkAt p i) = 0 := by
    have hn : linkAt p i ≠ l := by
      intro hh
      have hd := dist_boundary_le p 0 i
      rw [hh] at hd
      linarith
    simp [EuclideanSpace.basisFun_apply, hn]
  change (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) (linkAt p 0) +
    (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) (linkAt p 1) -
    (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) (linkAt p 2) -
    (EuclideanSpace.basisFun _ ℝ l : LinkSpace n) (linkAt p 3) = 0
  rw [h 0,h 1,h 2,h 3]
  ring

theorem plaquetteOperator_local (p q : Plaquette 4 (doubleIndex n))
    (hpq : 3 < separation p q) :
    plaquetteOperator n (EuclideanSpace.basisFun _ ℝ q) p = 0 := by
  apply fullCurl_zero_of_far _ (linkAt q 0) 2
  · intro l hl
    exact pairProject_zero_of_far _ (linkAt q 0) 1 (fullCurl_adjoint_zero_of_far q) l (by norm_num at *; exact hl)
  · rw [show (2:ℝ)+1=3 by norm_num]
    simpa only [separation, dist_comm] using hpq


theorem clm_apply_eq_sum_basis (T : CurlSpace n →L[ℝ] CurlSpace n) (y : CurlSpace n)
    (p : Plaquette 4 (doubleIndex n)) :
    T y p = ∑ q, y q * T (EuclideanSpace.basisFun _ ℝ q) p := by
  have he := (EuclideanSpace.basisFun _ ℝ).sum_repr y
  simp only [EuclideanSpace.basisFun_repr] at he
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

def stepOperator (n : ℕ) : CurlSpace n →L[ℝ] CurlSpace n :=
  ContinuousLinearMap.id ℝ _ - (1/256:ℝ) • plaquetteOperator n

theorem stepOperator_local (p q : Plaquette 4 (doubleIndex n)) (hpq : 3 < separation p q) :
    stepOperator n (EuclideanSpace.basisFun _ ℝ q) p = 0 := by
  have hn : p ≠ q := by intro he; subst q; norm_num [separation] at hpq
  change (EuclideanSpace.basisFun _ ℝ q : CurlSpace n) p -
    (1/256:ℝ) * plaquetteOperator n (EuclideanSpace.basisFun _ ℝ q) p = 0
  rw [plaquetteOperator_local p q hpq]
  simp [EuclideanSpace.basisFun_apply, hn]

theorem stepOperator_finitePropagation (k : ℕ) (p q : Plaquette 4 (doubleIndex n))
    (hpq : 3 * (k:ℝ) < separation p q) :
    (stepOperator n ^ k) (EuclideanSpace.basisFun _ ℝ q) p = 0 := by
  induction k generalizing p with
  | zero =>
    have hn : p ≠ q := by intro he; subst q; norm_num [separation] at hpq
    simp [EuclideanSpace.basisFun_apply, hn]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, clm_apply_eq_sum_basis]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hps : 3 < separation p s
    · rw [stepOperator_local p s hps, mul_zero]
    · have ht : separation p q ≤ separation p s + separation s q :=
        dist_triangle _ _ _
      have hsq : 3*(k:ℝ) < separation s q := by push Not at hps; norm_num at hpq; linarith
      rw [ih s hsq, zero_mul]

open Gaussian

def modeCurl (n : ℕ) (i : Mode n) : CurlSpace n := physicalCurl n (eigenbasis n i)

theorem modeCurl_apply (i : Mode n) (p : Plaquette 4 (doubleIndex n)) :
    modeCurl n i p = (eigenbasis n).repr (curvatureVector n p) i := by
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, curvatureVector_inner]
  rfl

theorem plaquetteOperator_mode (i : Mode n) :
    plaquetteOperator n (modeCurl n i) = eigenvalue n i • modeCurl n i := by
  rw [plaquetteOperator_eq]
  change physicalCurl n (precision n (eigenbasis n i)) = _
  rw [show precision n (eigenbasis n i) = eigenvalue n i • eigenbasis n i from
    (precision_symmetric n).apply_eigenvectorBasis rfl i, map_smul]
  rfl

theorem plaquetteOperator_basis (q : Plaquette 4 (doubleIndex n)) :
    plaquetteOperator n (EuclideanSpace.basisFun _ ℝ q) =
      ∑ i : Mode n, (eigenbasis n).repr (curvatureVector n q) i • modeCurl n i := by
  rw [plaquetteOperator_eq]
  change physicalCurl n (curvatureVector n q) = _
  conv_lhs => rw [← (eigenbasis n).sum_repr (curvatureVector n q)]
  simp only [map_sum, map_smul, modeCurl]

def spectralRatio (n : ℕ) (i : Mode n) : ℝ := 1 - eigenvalue n i / 256

theorem spectralRatio_nonneg (i : Mode n) : 0 ≤ spectralRatio n i := by
  have h := eigenvalue_upper i
  unfold spectralRatio
  linarith

theorem spectralRatio_le (i : Mode n) : spectralRatio n i ≤ 1-(1/1048576:ℝ) := by
  have h := eigenvalue_lower n i
  unfold spectralRatio
  linarith

theorem stepOperator_mode (i : Mode n) :
    stepOperator n (modeCurl n i) = spectralRatio n i • modeCurl n i := by
  change modeCurl n i - (1/256:ℝ) • plaquetteOperator n (modeCurl n i) = _
  rw [plaquetteOperator_mode, smul_smul]
  unfold spectralRatio
  module

theorem stepOperator_pow_mode (k : ℕ) (i : Mode n) :
    (stepOperator n ^ k) (modeCurl n i) = spectralRatio n i ^ k • modeCurl n i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, stepOperator_mode, smul_smul, pow_succ]

def curvatureProjection (n : ℕ) (q : Plaquette 4 (doubleIndex n)) : CurlSpace n :=
  ∑ i : Mode n, ((eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i) • modeCurl n i

theorem plaquetteOperator_projection (q : Plaquette 4 (doubleIndex n)) :
    plaquetteOperator n (curvatureProjection n q) =
      plaquetteOperator n (EuclideanSpace.basisFun _ ℝ q) := by
  rw [curvatureProjection, map_sum, plaquetteOperator_basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, plaquetteOperator_mode, smul_smul, div_mul_cancel₀ _ (ne_of_gt (eigenvalue_pos n i))]

theorem stepOperator_complement (q : Plaquette 4 (doubleIndex n)) :
    stepOperator n (EuclideanSpace.basisFun _ ℝ q - curvatureProjection n q) =
      EuclideanSpace.basisFun _ ℝ q - curvatureProjection n q := by
  change _ - (1/256:ℝ) • plaquetteOperator n (_ - _) = _
  simp only [map_sub, plaquetteOperator_projection, sub_self, smul_zero, sub_zero]
  rfl

theorem stepOperator_pow_complement (k : ℕ) (q : Plaquette 4 (doubleIndex n)) :
    (stepOperator n ^ k) (EuclideanSpace.basisFun _ ℝ q - curvatureProjection n q) =
      EuclideanSpace.basisFun _ ℝ q - curvatureProjection n q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, stepOperator_complement]


theorem curvatureProjection_apply (p q : Plaquette 4 (doubleIndex n)) :
    curvatureProjection n q p = ∑ i : Mode n,
      (eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i := by
  simp only [curvatureProjection, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, modeCurl_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem stepOperator_pow_projection_apply (k : ℕ) (p q : Plaquette 4 (doubleIndex n)) :
    (stepOperator n ^ k) (curvatureProjection n q) p = ∑ i : Mode n,
      ((eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i) * spectralRatio n i ^ k := by
  simp only [curvatureProjection, map_sum, map_smul, stepOperator_pow_mode,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, modeCurl_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem curvatureProjection_eq_remainder (k : ℕ) (p q : Plaquette 4 (doubleIndex n))
    (hpq : 3*(k:ℝ) < separation p q) :
    curvatureProjection n q p = (stepOperator n ^ k) (curvatureProjection n q) p := by
  have hh := congrArg (fun y : CurlSpace n => y p) (stepOperator_pow_complement k q)
  rw [map_sub, PiLp.sub_apply, stepOperator_finitePropagation k p q hpq, PiLp.sub_apply] at hh
  have hn : p ≠ q := by
    intro he
    subst q
    have hk : (0:ℝ) ≤ 3*(k:ℝ) := by positivity
    simp only [separation, dist_self] at hpq
    linarith
  have hz : (EuclideanSpace.basisFun _ ℝ q : CurlSpace n) p = 0 := by
    simp [EuclideanSpace.basisFun_apply, hn]
  rw [hz] at hh
  linarith

def inverseTest (n : ℕ) (q : Plaquette 4 (doubleIndex n)) : physicalSubspace n :=
  ∑ i : Mode n, ((eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i) • eigenbasis n i

theorem physicalCurl_inverseTest (q : Plaquette 4 (doubleIndex n)) :
    physicalCurl n (inverseTest n q) = curvatureProjection n q := by
  simp only [inverseTest, curvatureProjection, map_sum, map_smul, modeCurl]

theorem precision_inverseTest (q : Plaquette 4 (doubleIndex n)) :
    precision n (inverseTest n q) = curvatureVector n q := by
  rw [inverseTest, map_sum]
  conv_rhs => rw [← (eigenbasis n).sum_repr (curvatureVector n q)]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, show precision n (eigenbasis n i) = eigenvalue n i • eigenbasis n i from
    (precision_symmetric n).apply_eigenvectorBasis rfl i, smul_smul,
    div_mul_cancel₀ _ (ne_of_gt (eigenvalue_pos n i))]

theorem projection_complement_orthogonal (q : Plaquette 4 (doubleIndex n)) :
    inner ℝ (curvatureProjection n q) (EuclideanSpace.basisFun _ ℝ q-curvatureProjection n q) = 0 := by
  have hz : (physicalCurl n).adjoint
      (EuclideanSpace.basisFun _ ℝ q-curvatureProjection n q) = 0 := by
    rw [map_sub, ← physicalCurl_inverseTest q]
    change curvatureVector n q - precision n (inverseTest n q) = 0
    rw [precision_inverseTest, sub_self]
  rw [← physicalCurl_inverseTest q, ← ContinuousLinearMap.adjoint_inner_right,
    physicalCurl_inverseTest q, hz, inner_zero_right]

theorem projection_diagonal_eq_norm_sq (q : Plaquette 4 (doubleIndex n)) :
    curvatureProjection n q q = ‖curvatureProjection n q‖^2 := by
  have h := projection_complement_orthogonal q
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm,
    EuclideanSpace.basisFun_inner] at h
  linarith

theorem norm_projection_sq_le_one (q : Plaquette 4 (doubleIndex n)) :
    ‖curvatureProjection n q‖^2 ≤ 1 := by
  have h := sq_nonneg ‖EuclideanSpace.basisFun _ ℝ q-curvatureProjection n q‖
  rw [norm_sub_sq_real, (EuclideanSpace.basisFun _ ℝ).norm_eq_one,
    EuclideanSpace.basisFun_inner, projection_diagonal_eq_norm_sq] at h
  nlinarith

theorem sum_mode_squares_le (p : Plaquette 4 (doubleIndex n)) :
    ∑ i : Mode n, ((eigenbasis n).repr (curvatureVector n p) i)^2 / eigenvalue n i ≤ 1 := by
  have h := norm_projection_sq_le_one p
  rw [← projection_diagonal_eq_norm_sq, curvatureProjection_apply] at h
  simpa only [pow_two] using h

theorem projection_symmetric (p q : Plaquette 4 (doubleIndex n)) :
    curvatureProjection n q p = curvatureProjection n p q := by
  simp only [curvatureProjection_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem sum_abs_mode_weights_le (p q : Plaquette 4 (doubleIndex n)) :
    ∑ i : Mode n, |(eigenbasis n).repr (curvatureVector n p) i *
      (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i| ≤ 1 := by
  have hterm (i : Mode n) :
      |(eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i| ≤
      (((eigenbasis n).repr (curvatureVector n p) i)^2 / eigenvalue n i +
        ((eigenbasis n).repr (curvatureVector n q) i)^2 / eigenvalue n i)/2 := by
    let a := (eigenbasis n).repr (curvatureVector n p) i
    let b := (eigenbasis n).repr (curvatureVector n q) i
    have hab : |a*b| ≤ (a^2+b^2)/2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
    have hd := div_le_div_of_nonneg_right hab (eigenvalue_pos n i).le
    rw [abs_div, abs_of_pos (eigenvalue_pos n i)]
    calc
      _ ≤ (a^2+b^2)/2/eigenvalue n i := hd
      _ = _ := by dsimp [a,b]; ring
  calc
    _ ≤ ∑ i : Mode n, (((eigenbasis n).repr (curvatureVector n p) i)^2 / eigenvalue n i +
        ((eigenbasis n).repr (curvatureVector n q) i)^2 / eigenvalue n i)/2 :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ((∑ i : Mode n, ((eigenbasis n).repr (curvatureVector n p) i)^2 / eigenvalue n i) +
        (∑ i : Mode n, ((eigenbasis n).repr (curvatureVector n q) i)^2 / eigenvalue n i))/2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [sum_mode_squares_le p, sum_mode_squares_le q]

theorem abs_projection_le (p q : Plaquette 4 (doubleIndex n)) :
    |curvatureProjection n q p| ≤ 1 := by
  rw [curvatureProjection_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_mode_weights_le p q)

theorem abs_remainder_le (k : ℕ) (p q : Plaquette 4 (doubleIndex n)) :
    |(stepOperator n ^ k) (curvatureProjection n q) p| ≤
      1 * (1-(1/1048576:ℝ))^k := by
  rw [stepOperator_pow_projection_apply]
  calc
    _ ≤ ∑ i : Mode n, |(eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i| * (1-(1/1048576:ℝ))^k := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (pow_nonneg (spectralRatio_nonneg i) k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spectralRatio_nonneg i) (spectralRatio_le i) k)
        (abs_nonneg _)
    _ = (∑ i : Mode n, |(eigenbasis n).repr (curvatureVector n p) i *
        (eigenbasis n).repr (curvatureVector n q) i / eigenvalue n i|) * (1-(1/1048576:ℝ))^k :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_mode_weights_le p q) (by positivity)


/-- An explicit conservative rate, in fine-link circle sup distance. -/
def decayRate : ℝ := 1/6291456

/-- A volume-independent envelope for one scalar curvature component. -/
def decayConstant : ℝ := Real.exp 1

theorem decayRate_pos : 0 < decayRate := by norm_num [decayRate]
theorem decayConstant_pos : 0 < decayConstant := by unfold decayConstant; positivity

theorem ratio_pow_le_exp (k : ℕ) :
    (1-(1/1048576:ℝ))^k ≤ Real.exp (-(1/1048576:ℝ)*(k:ℝ)) := by
  have h : 1-(1/1048576:ℝ) ≤ Real.exp (-(1/1048576:ℝ)) := by
    have hh := Real.add_one_le_exp (-(1/1048576:ℝ))
    linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-(1/1048576:ℝ)) h k
  simpa [← Real.exp_nat_mul, mul_comm] using hh

theorem abs_curvatureProjection_decay (p q : Plaquette 4 (doubleIndex n)) :
    |curvatureProjection n q p| ≤ decayConstant * Real.exp (-decayRate * separation p q) := by
  have hd : 0 ≤ separation p q := dist_nonneg
  by_cases hz : separation p q = 0
  · rw [hz]
    simp only [mul_zero, Real.exp_zero, mul_one]
    apply (abs_projection_le p q).trans
    have he : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
    unfold decayConstant
    linarith
  · have hp : 0 < separation p q := lt_of_le_of_ne hd (Ne.symm hz)
    let k : ℕ := ⌊separation p q / 6⌋₊
    have hk : (k:ℝ) ≤ separation p q / 6 := Nat.floor_le (by positivity)
    have hk' : separation p q / 6 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hdist : 3*(k:ℝ) < separation p q := by linarith
    rw [curvatureProjection_eq_remainder k p q hdist]
    calc
      _ ≤ 1 * (1-(1/1048576:ℝ))^k := abs_remainder_le k p q
      _ ≤ 1 * Real.exp (-(1/1048576:ℝ)*(k:ℝ)) :=
        mul_le_mul_of_nonneg_left (ratio_pow_le_exp k) (by norm_num)
      _ ≤ decayConstant * Real.exp (-decayRate * separation p q) := by
        rw [decayConstant, ← Real.exp_add]
        simp only [one_mul]
        apply Real.exp_le_exp.mpr
        unfold decayRate
        linarith

open MeasureTheory _root_.ProbabilityTheory

theorem curvature_covariance_eq_projection {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) :
    covariance (fun A : physicalSubspace n => curl (A : LinkSpace n) p)
      (fun A : physicalSubspace n => curl (A : LinkSpace n) q) (law n β) =
      curvatureProjection n q p / β := by
  rw [curvature_covariance_eq hβ, curvatureProjection_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Spatial decay for the normalized physical-fiber Gaussian, uniformly in volume.
No locality of the orthogonal gauge projection is assumed: the proof uses the
local pair projection and the finite-range plaquette operator. -/
theorem curvature_covariance_decay {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) :
    |covariance (fun A : physicalSubspace n => curl (A : LinkSpace n) p)
      (fun A : physicalSubspace n => curl (A : LinkSpace n) q) (law n β)| ≤
      (decayConstant/β) * Real.exp (-decayRate * separation p q) := by
  rw [curvature_covariance_eq_projection hβ, abs_div, abs_of_pos hβ]
  calc
    _ ≤ (decayConstant * Real.exp (-decayRate * separation p q))/β :=
      div_le_div_of_nonneg_right (abs_curvatureProjection_decay p q) hβ.le
    _ = _ := by ring


theorem sum_exp_separation_le {a : ℝ} (ha : 0 < a) (p : Plaquette 4 (doubleIndex n)) :
    ∑ q : Plaquette 4 (doubleIndex n), Real.exp (-a * separation p q) ≤
      16 * exponentialVolumeBound 4 a := by
  have he : (∑ q : Plaquette 4 (doubleIndex n), Real.exp (-a * separation p q)) =
      ∑ l : Link 4 (doubleIndex n),
        ((univ.filter (fun q : Plaquette 4 (doubleIndex n) => linkAt q 0 = l)).card : ℝ) *
          Real.exp (-a * dist (linkAt p 0) l) := by
    rw [← Finset.sum_fiberwise (univ : Finset (Plaquette 4 (doubleIndex n)))
      (fun q => linkAt q 0) (fun q => Real.exp (-a * separation p q))]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = ∑ _q ∈ univ.filter (fun q : Plaquette 4 (doubleIndex n) => linkAt q 0 = l),
          Real.exp (-a * dist (linkAt p 0) l) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [separation, (Finset.mem_filter.mp hq).2]
      _ = _ := by simp
  rw [he]
  calc
    _ ≤ ∑ l : Link 4 (doubleIndex n), 16 * Real.exp (-a * dist (linkAt p 0) l) := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast card_linkAt_fiber_le l 0
    _ ≤ 16 * exponentialVolumeBound 4 a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_dist_le (by norm_num) ha (linkAt p 0)) (by norm_num)

theorem curvature_covariance_weighted_sum {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    ∑ q : Plaquette 4 (doubleIndex n), Real.exp ((decayRate/2)*separation p q) *
      |covariance (fun A : physicalSubspace n => curl (A : LinkSpace n) p)
        (fun A : physicalSubspace n => curl (A : LinkSpace n) q) (law n β)| ≤
      (16*decayConstant/β) * exponentialVolumeBound 4 (decayRate/2) := by
  calc
    _ ≤ ∑ q : Plaquette 4 (doubleIndex n), (decayConstant/β) *
        Real.exp (-(decayRate/2)*separation p q) := by
      apply Finset.sum_le_sum
      intro q _
      calc
        _ ≤ Real.exp ((decayRate/2)*separation p q) *
            ((decayConstant/β)*Real.exp (-decayRate*separation p q)) :=
          mul_le_mul_of_nonneg_left (curvature_covariance_decay hβ p q) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_exp_separation_le
        (show 0 < decayRate/2 from div_pos decayRate_pos (by norm_num)) p) (div_pos decayConstant_pos hβ).le
      calc
        _ ≤ (decayConstant/β) * (16 * exponentialVolumeBound 4 (decayRate/2)) := h
        _ = _ := by ring

/-- Curvature is a nonzero physical observable at every volume. -/
theorem exists_curvatureVector_ne_zero (n : ℕ) :
    ∃ p : Plaquette 4 (doubleIndex n), curvatureVector n p ≠ 0 := by
  by_contra h
  push Not at h
  let : Nontrivial (physicalSubspace n) := physicalSubspace_nontrivial n
  obtain ⟨A, hA⟩ := exists_ne (0 : physicalSubspace n)
  have hc (p : Plaquette 4 (doubleIndex n)) : curl (A : LinkSpace n) p = 0 := by
    rw [← curvatureVector_inner, h p, inner_zero_left]
  have he := physical_energy_bound A
  have hz : curlEnergy (A : LinkSpace n) = 0 := by simp [curlEnergy, hc]
  rw [hz, mul_zero] at he
  have hn : ‖A‖ = 0 := by nlinarith [norm_nonneg A]
  exact hA (norm_eq_zero.mp hn)

end Spatial


/-! ## Physically normalized quadratic Wilson energy -/

namespace Gaussian
open MeasureTheory _root_.ProbabilityTheory

@[simp] theorem integral_id_law (n : ℕ) (β : ℝ) :
    (∫ A : physicalSubspace n, A ∂law n β) = 0 := by
  change (∫ A : physicalSubspace n, A ∂(multivariateGaussian 0 (covarianceMatrix n β)).map
    ((eigenbasis n).repr.symm : EuclideanSpace ℝ (Mode n) →L[ℝ] physicalSubspace n)) = 0
  rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

def curvatureTest (n : ℕ) (p : Plaquette 4 (doubleIndex n)) : physicalSubspace n →L[ℝ] ℝ :=
  innerSL ℝ (curvatureVector n p)

@[simp] theorem curvatureTest_apply (p : Plaquette 4 (doubleIndex n)) (A : physicalSubspace n) :
    curvatureTest n p A = curl (A : LinkSpace n) p := curvatureVector_inner p A

@[simp] theorem integral_curvatureTest (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (∫ A, curvatureTest n p A ∂law n β) = 0 := by
  rw [IsGaussian.integral_dual, integral_id_law, map_zero]

/-- Three independent Lie-algebra colors with the actual normalized physical law. -/
def colorLaw (n : ℕ) (β : ℝ) : Measure (Fin 3 → physicalSubspace n) :=
  Measure.pi fun _ : Fin 3 => law n β

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (colorLaw n β) := by
  unfold colorLaw
  infer_instance

def squareEnergy (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (A : Fin 3 → physicalSubspace n) : ℝ := ∑ i : Fin 3, (curvatureTest n p (A i))^2

/-- The centered beta-normalized leading term of the genuine Wilson potential. -/
def energyMark (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n))
    (A : Fin 3 → physicalSubspace n) : ℝ :=
  (β/2) * (squareEnergy n p A - ∫ B, squareEnergy n p B ∂colorLaw n β)

theorem memLp_squareEnergy (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    MemLp (squareEnergy n p) 2 (colorLaw n β) := by
  apply memLp_finsetSum
  intro i _
  exact (ProbabilityTheory.GaussianMoments.memLp_sq_dual (curvatureTest n p)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 3 => law n β) i)

theorem energyMark_covariance_eq {β : ℝ} (hβ : 0 < β) (p q : Plaquette 4 (doubleIndex n)) :
    covariance (energyMark n β p) (energyMark n β q) (colorLaw n β) =
      (3/2:ℝ) * (Spatial.curvatureProjection n q p)^2 := by
  unfold energyMark
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left ((memLp_squareEnergy β p).integrable (by norm_num)),
    covariance_sub_const_right ((memLp_squareEnergy β q).integrable (by norm_num))]
  have hc := ProbabilityTheory.GaussianMoments.covariance_sum_sq_pi (ι := Fin 3)
    (curvatureTest n p) (curvatureTest n q) (integral_curvatureTest β p) (integral_curvatureTest β q)
  change covariance (squareEnergy n p) (squareEnergy n q) (colorLaw n β) = _ at hc
  rw [hc]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hk : covariance (curvatureTest n p) (curvatureTest n q) (law n β) =
      Spatial.curvatureProjection n q p / β := by
    simpa only [← curvatureTest_apply] using Spatial.curvature_covariance_eq_projection hβ p q
  rw [hk]
  field_simp [ne_of_gt hβ]

/-- The normalization removes every beta factor from this quadratic covariance. -/
theorem energyMark_covariance_independent_beta {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (p q : Plaquette 4 (doubleIndex n)) :
    covariance (energyMark n β p) (energyMark n β q) (colorLaw n β) =
      covariance (energyMark n γ p) (energyMark n γ q) (colorLaw n γ) := by
  rw [energyMark_covariance_eq hβ, energyMark_covariance_eq hγ]


/-- The universal envelope for physically normalized quadratic Wilson marks. -/
def energyDecayConstant : ℝ := (3/2:ℝ) * Spatial.decayConstant^2

theorem energyDecayConstant_pos : 0 < energyDecayConstant := by
  unfold energyDecayConstant
  exact mul_pos (by norm_num) (sq_pos_of_pos Spatial.decayConstant_pos)

theorem energyMark_covariance_nonneg {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) :
    0 ≤ covariance (energyMark n β p) (energyMark n β q) (colorLaw n β) := by
  rw [energyMark_covariance_eq hβ]
  positivity

/-- Spatial decay survives the physical beta normalization, without a beta gain. -/
theorem energyMark_covariance_decay {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) :
    |covariance (energyMark n β p) (energyMark n β q) (colorLaw n β)| ≤
      energyDecayConstant * Real.exp (-(2*Spatial.decayRate)*Spatial.separation p q) := by
  rw [energyMark_covariance_eq hβ, abs_of_nonneg (by positivity)]
  have hs := pow_le_pow_left₀ (abs_nonneg (Spatial.curvatureProjection n q p))
    (Spatial.abs_curvatureProjection_decay p q) 2
  rw [sq_abs] at hs
  calc
    _ ≤ (3/2:ℝ) * (Spatial.decayConstant * Real.exp (-Spatial.decayRate*Spatial.separation p q))^2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ) * (-Spatial.decayRate*Spatial.separation p q) =
        -(2*Spatial.decayRate)*Spatial.separation p q by ring]
      unfold energyDecayConstant
      ring

theorem energyMark_covariance_weighted_sum {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    ∑ q : Plaquette 4 (doubleIndex n), Real.exp (Spatial.decayRate*Spatial.separation p q) *
      |covariance (energyMark n β p) (energyMark n β q) (colorLaw n β)| ≤
      16*energyDecayConstant * exponentialVolumeBound 4 Spatial.decayRate := by
  calc
    _ ≤ ∑ q : Plaquette 4 (doubleIndex n), energyDecayConstant *
        Real.exp (-Spatial.decayRate*Spatial.separation p q) := by
      apply Finset.sum_le_sum
      intro q _
      calc
        _ ≤ Real.exp (Spatial.decayRate*Spatial.separation p q) *
            (energyDecayConstant*Real.exp (-(2*Spatial.decayRate)*Spatial.separation p q)) :=
          mul_le_mul_of_nonneg_left (energyMark_covariance_decay hβ p q) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ energyDecayConstant * (16*exponentialVolumeBound 4 Spatial.decayRate) :=
          mul_le_mul_of_nonneg_left (Spatial.sum_exp_separation_le Spatial.decayRate_pos p)
            energyDecayConstant_pos.le
        _ = _ := by ring

theorem memLp_energyMark (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    MemLp (energyMark n β p) 2 (colorLaw n β) :=
  ((memLp_squareEnergy β p).sub (memLp_const _)).const_mul (β/2)

/-- The normalized energy covariance is nonzero at every volume and beta>0. -/
theorem exists_energyMark_variance_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ p : Plaquette 4 (doubleIndex n), 0 < variance (energyMark n β p) (colorLaw n β) := by
  obtain ⟨p, hp⟩ := Spatial.exists_curvatureVector_ne_zero n
  have hv := variance_pos (β := (1:ℝ)) (by norm_num) hp
  have hk : 0 < Spatial.curvatureProjection n p p := by
    rw [← covariance_self (by fun_prop)] at hv
    simp only [curvatureVector_inner] at hv
    rw [Spatial.curvature_covariance_eq_projection (by norm_num)] at hv
    simpa using hv
  refine ⟨p, ?_⟩
  rw [← covariance_self (memLp_energyMark β p).aemeasurable, energyMark_covariance_eq hβ]
  exact mul_pos (by norm_num) (sq_pos_of_pos hk)


/-- The unweighted total energy influence is bounded by three halves. -/
theorem energyMark_covariance_row_sum {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    ∑ q : Plaquette 4 (doubleIndex n),
      |covariance (energyMark n β p) (energyMark n β q) (colorLaw n β)| ≤ (3/2:ℝ) := by
  simp_rw [energyMark_covariance_eq hβ,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (sq_nonneg _))]
  rw [← Finset.mul_sum]
  simp_rw [Spatial.projection_symmetric p]
  rw [← EuclideanSpace.real_norm_sq_eq]
  have h := Spatial.norm_projection_sq_le_one (n := n) p
  nlinarith

/-- The same quadratic energy with an explicitly supplied retained curvature.
No identification with a nonlinear conditional mean is built into this definition. -/
def energyMarkWithBackground (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) (h : Fin 3 → ℝ)
    (A : Fin 3 → physicalSubspace n) : ℝ :=
  (β/2) * ((∑ i, (curvatureTest n p (A i)+h i)^2) -
    ∫ B, ∑ i, (curvatureTest n p (B i)+h i)^2 ∂colorLaw n β)

@[simp] theorem energyMarkWithBackground_zero (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    energyMarkWithBackground n β p 0 = energyMark n β p := by
  ext A
  simp [energyMarkWithBackground, energyMark, squareEnergy]

/-- A retained background contributes a linear-fluctuation covariance.
This term is not suppressed when the background is of order beta^(-1/2). -/
theorem energyMarkWithBackground_covariance {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) (a b : Fin 3 → ℝ) :
    covariance (energyMarkWithBackground n β p a) (energyMarkWithBackground n β q b) (colorLaw n β) =
      (3/2:ℝ) * (Spatial.curvatureProjection n q p)^2 +
        β * Spatial.curvatureProjection n q p * ∑ i, a i*b i := by
  have hmem (s : Plaquette 4 (doubleIndex n)) (c : Fin 3 → ℝ) :
      MemLp (fun A : Fin 3 → physicalSubspace n => ∑ i, (curvatureTest n s (A i)+c i)^2) 2
        (colorLaw n β) := by
    apply memLp_finsetSum
    intro i _
    exact (GaussianMoments.memLp_shift_sq (curvatureTest n s) (c i)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 => law n β) i)
  unfold energyMarkWithBackground
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left ((hmem p a).integrable (by norm_num)),
    covariance_sub_const_right ((hmem q b).integrable (by norm_num))]
  have hc := GaussianMoments.covariance_sum_shift_sq_pi (curvatureTest n p) (curvatureTest n q)
    a b (integral_curvatureTest β p) (integral_curvatureTest β q)
  rw [colorLaw, hc]
  have hk : covariance (curvatureTest n p) (curvatureTest n q) (law n β) =
      Spatial.curvatureProjection n q p / β := by
    simpa only [← curvatureTest_apply] using Spatial.curvature_covariance_eq_projection hβ p q
  simp_rw [hk, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (∑ i : Fin 3, 4*a i*b i*(Spatial.curvatureProjection n q p/β)) =
      (4*Spatial.curvatureProjection n q p/β)*∑ i, a i*b i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  field_simp [ne_of_gt hβ]
  ring

/-- The precise extra background budget needed in addition to the centered
projection-square covariance. Both beta-weighted curvature squares must be controlled. -/
theorem energyMarkWithBackground_covariance_error {β B : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) (a b : Fin 3 → ℝ)
    (ha : β * ∑ i, (a i)^2 ≤ B) (hb : β * ∑ i, (b i)^2 ≤ B) :
    |covariance (energyMarkWithBackground n β p a) (energyMarkWithBackground n β q b) (colorLaw n β) -
      covariance (energyMark n β p) (energyMark n β q) (colorLaw n β)| ≤
      B * Spatial.decayConstant * Real.exp (-Spatial.decayRate * Spatial.separation p q) := by
  have hB : 0 ≤ B := le_trans (by positivity) ha
  have hsum : |∑ i : Fin 3, a i*b i| ≤ ((∑ i, (a i)^2)+(∑ i, (b i)^2))/2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i : Fin 3, ((a i)^2+(b i)^2)/2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := sq_nonneg (|a i|-|b i|)
        rw [abs_mul]
        nlinarith [sq_abs (a i), sq_abs (b i)]
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hscaled : |β*(∑ i : Fin 3, a i*b i)| ≤ B := by
    rw [abs_mul, abs_of_pos hβ]
    have h := mul_le_mul_of_nonneg_left hsum hβ.le
    linarith
  rw [energyMarkWithBackground_covariance hβ, energyMark_covariance_eq hβ, add_sub_cancel_left]
  calc
    _ = |β*(∑ i : Fin 3, a i*b i)| * |Spatial.curvatureProjection n q p| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ B * (Spatial.decayConstant * Real.exp (-Spatial.decayRate * Spatial.separation p q)) :=
      mul_le_mul hscaled (Spatial.abs_curvatureProjection_decay p q) (abs_nonneg _ ) hB
    _ = _ := by ring


end Gaussian

namespace LocalRemainder
open scoped Matrix.Norms.Frobenius

section NormedRing
variable {R : Type*} [NormedRing R]

/-- Ordered four-factor expansion, preserving every noncommutative product. -/
theorem ordered_four_remainder (a b c d : R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) :
    ‖(1+a)*(1+b)*(1+c)*(1+d)-1-(a+b+c+d)‖ ≤ 11*r^2 := by
  have hab : ‖a*b‖ ≤ r^2 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg a, norm_nonneg b])
  have hfirst : ‖a+b+a*b‖ ≤ 3*r := by
    have h := norm_add_le (a+b) (a*b)
    have h' := norm_add_le a b
    nlinarith [sq_nonneg r]
  have hsecond : ‖a*b+(a+b+a*b)*c‖ ≤ 4*r^2 := by
    calc
      _ ≤ ‖a*b‖ + ‖(a+b+a*b)*c‖ := norm_add_le _ _
      _ ≤ r^2 + (3*r)*r := add_le_add hab ((norm_mul_le _ _).trans
        (mul_le_mul hfirst hc (norm_nonneg _) (by positivity)))
      _ = _ := by ring
  have hwhole : ‖a+b+c+(a*b+(a+b+a*b)*c)‖ ≤ 7*r := by
    have h := norm_add_le (a+b+c) (a*b+(a+b+a*b)*c)
    have h' := norm_add_le (a+b) c
    have h'' := norm_add_le a b
    nlinarith
  have he : (1+a)*(1+b)*(1+c)*(1+d)-1-(a+b+c+d) =
      (a*b+(a+b+a*b)*c) + (a+b+c+(a*b+(a+b+a*b)*c))*d := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖a*b+(a+b+a*b)*c‖ + ‖(a+b+c+(a*b+(a+b+a*b)*c))*d‖ := norm_add_le _ _
    _ ≤ 4*r^2 + (7*r)*r := add_le_add hsecond ((norm_mul_le _ _).trans
      (mul_le_mul hwhole hd (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end NormedRing


open SU2WilsonBlockPilot StrongCouplingCrossing

/-- The increment in the original matrix realization of SU(2). -/
def increment (U : SU2) : Matrix (Fin 2) (Fin 2) ℂ := U.val-1

def linearPlaquette (v : Fin 4 → SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  increment (v 0)+increment (v 1)-increment (v 2)-increment (v 3)

theorem norm_sq_eq_matrixSquare (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖A‖^2 = matrixSquare A := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]
  rfl

theorem increment_star_relation (U : SU2) :
    star (increment U)+increment U = -(increment U * star (increment U)) := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.property)
  change U.val * star U.val = 1 at hu
  calc
    _ = U.val*star U.val-1-(increment U * star (increment U)) := by
      simp only [increment, star_sub, star_one]
      noncomm_ring
    _ = _ := by rw [hu]; noncomm_ring

theorem norm_increment_star_correction (U : SU2) {r : ℝ} (hr0 : 0 ≤ r)
    (hU : ‖increment U‖ ≤ r) : ‖star (increment U)+increment U‖ ≤ r^2 := by
  rw [increment_star_relation, norm_neg]
  calc
    _ ≤ ‖increment U‖ * ‖star (increment U)‖ := norm_mul_le _ _
    _ ≤ r^2 := by rw [norm_star]; nlinarith [norm_nonneg (increment U)]

/-- Noncommutative plaquette remainder on a local Frobenius ball around identity. -/
theorem norm_holonomy_sub_linear (v : Fin 4 → SU2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : ∀ i, ‖increment (v i)‖ ≤ r) :
    ‖(holonomy v).val-1-linearPlaquette v‖ ≤ 13*r^2 := by
  have h := ordered_four_remainder (increment (v 0)) (increment (v 1))
    (star (increment (v 2))) (star (increment (v 3))) hr0 hr1
    (hv 0) (hv 1) (by simpa only [norm_star] using hv 2) (by simpa only [norm_star] using hv 3)
  have hprod : (1+increment (v 0))*(1+increment (v 1))*(1+star (increment (v 2)))*
      (1+star (increment (v 3))) = (holonomy v).val := by
    simp only [increment, star_sub, star_one, holonomy, Submonoid.coe_mul,
      ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
    noncomm_ring
  rw [hprod] at h
  have he : (holonomy v).val-1-linearPlaquette v =
      ((holonomy v).val-1-(increment (v 0)+increment (v 1)+star (increment (v 2))+star (increment (v 3)))) +
      ((star (increment (v 2))+increment (v 2))+(star (increment (v 3))+increment (v 3))) := by
    unfold linearPlaquette
    abel
  rw [he]
  have h2 := norm_increment_star_correction (v 2) hr0 (hv 2)
  have h3 := norm_increment_star_correction (v 3) hr0 (hv 3)
  have hh := norm_add_le (star (increment (v 2))+increment (v 2)) (star (increment (v 3))+increment (v 3))
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_linearPlaquette_le (v : Fin 4 → SU2) {r : ℝ} (hv : ∀ i, ‖increment (v i)‖ ≤ r) :
    ‖linearPlaquette v‖ ≤ 4*r := by
  unfold linearPlaquette
  have h1 := norm_add_le (increment (v 0)) (increment (v 1))
  have h2 := norm_sub_le (increment (v 0)+increment (v 1)) (increment (v 2))
  have h3 := norm_sub_le (increment (v 0)+increment (v 1)-increment (v 2)) (increment (v 3))
  linarith [hv 0,hv 1,hv 2,hv 3]

/-- A cubic action error for the actual ordered SU(2) plaquette, with the
Wilson coefficient one quarter of the Hilbert--Schmidt square. -/
theorem potential_quadratic_remainder (v : Fin 4 → SU2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : ∀ i, ‖increment (v i)‖ ≤ r) :
    |SU2WilsonBlockIntegration.potential (holonomy v) - (1/4:ℝ)*matrixSquare (linearPlaquette v)| ≤
      (273/4:ℝ)*r^3 := by
  have hr := norm_holonomy_sub_linear v hr0 hr1 hv
  have hl := norm_linearPlaquette_le v hv
  have hh : ‖(holonomy v).val-1‖ ≤ 17*r := by
    calc
      _ = ‖((holonomy v).val-1-linearPlaquette v)+linearPlaquette v‖ := by congr 1; abel
      _ ≤ ‖(holonomy v).val-1-linearPlaquette v‖+‖linearPlaquette v‖ := norm_add_le _ _
      _ ≤ 17*r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hdiff := abs_norm_sub_norm_le ((holonomy v).val-1) (linearPlaquette v)
  have hsum : ‖(holonomy v).val-1‖+‖linearPlaquette v‖ ≤ 21*r := by linarith
  rw [potential_eq_matrixSquare, ← norm_sq_eq_matrixSquare, ← norm_sq_eq_matrixSquare]
  calc
    _ = (1/4:ℝ) * (|‖(holonomy v).val-1‖-‖linearPlaquette v‖| *
        (‖(holonomy v).val-1‖+‖linearPlaquette v‖)) := by
      have he : (1/4:ℝ)*‖(holonomy v).val-1‖^2-(1/4:ℝ)*‖linearPlaquette v‖^2 =
          (1/4:ℝ)*(‖(holonomy v).val-1‖-‖linearPlaquette v‖)*
            (‖(holonomy v).val-1‖+‖linearPlaquette v‖) := by ring
      rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      ring
    _ ≤ (1/4:ℝ) * ((13*r^2)*(21*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hdiff.trans hr) hsum
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The local cubic bound extends globally by boundedness of the group
potential. This does not assert that the cubic error is integrably small. -/
theorem potential_quadratic_remainder_global (v : Fin 4 → SU2) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i, ‖increment (v i)‖ ≤ r) :
    |SU2WilsonBlockIntegration.potential (holonomy v) - (1/4:ℝ)*matrixSquare (linearPlaquette v)| ≤
      (273/4:ℝ)*r^3 := by
  by_cases h : r ≤ 1
  · exact potential_quadratic_remainder v hr h hv
  · have h1 : 1 ≤ r := le_of_not_ge h
    have hl := norm_linearPlaquette_le v hv
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*r)).mpr hl
    have hp := SU2WilsonBlockIntegration.potential_bounds (holonomy v)
    rw [← norm_sq_eq_matrixSquare]
    have hsq : 1 ≤ r^2 := by nlinarith
    have hc : r^2 ≤ r^3 := by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ r-1 by linarith)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ‖linearPlaquette v‖]

/-- Bounded Lipschitz tests pay for large increments without discarding any
configuration. Coupling is written s^3 to expose the resulting inverse-s rate. -/
theorem bounded_test_quadratic_error_le (v : Fin 4 → SU2) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : ∀ i, ‖increment (v i)‖ ≤ r)
    (Φ : ℝ → ℝ) (hΦ : LipschitzWith 1 Φ) (hbound : ∀ x, |Φ x| ≤ 1) :
    |Φ (s^3*SU2WilsonBlockIntegration.potential (holonomy v)) -
      Φ ((s^3/4)*matrixSquare (linearPlaquette v))| ≤ (273/4:ℝ)*s^2*r^2 := by
  have hL : |Φ (s^3*SU2WilsonBlockIntegration.potential (holonomy v)) -
      Φ ((s^3/4)*matrixSquare (linearPlaquette v))| ≤
      s^3*|SU2WilsonBlockIntegration.potential (holonomy v) - (1/4:ℝ)*matrixSquare (linearPlaquette v)| := by
    have h := hΦ.dist_le_mul (s^3*SU2WilsonBlockIntegration.potential (holonomy v))
      ((s^3/4)*matrixSquare (linearPlaquette v))
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    calc
      _ ≤ |s^3*SU2WilsonBlockIntegration.potential (holonomy v) -
          (s^3/4)*matrixSquare (linearPlaquette v)| := h
      _ = |s^3*(SU2WilsonBlockIntegration.potential (holonomy v) -
          (1/4:ℝ)*matrixSquare (linearPlaquette v))| := by congr 1; ring
      _ = _ := by rw [abs_mul,abs_of_nonneg (pow_nonneg hs 3)]
  have hsmall := mul_le_mul_of_nonneg_left (potential_quadratic_remainder_global v hr hv)
    (pow_nonneg hs 3)
  by_cases h : s*r ≤ 1
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (273/4:ℝ)*s^2*r^2 by positivity)
    exact hL.trans (hsmall.trans (by nlinarith))
  · have hh : 1 ≤ s^2*r^2 := by nlinarith [sq_nonneg (s*r-1)]
    have hb := abs_sub (Φ (s^3*SU2WilsonBlockIntegration.potential (holonomy v)))
      (Φ ((s^3/4)*matrixSquare (linearPlaquette v)))
    nlinarith [hbound (s^3*SU2WilsonBlockIntegration.potential (holonomy v)),
      hbound ((s^3/4)*matrixSquare (linearPlaquette v))]


/-- The global cubic action error squared is paid by four sixth moments,
with the physical beta normalization retained. -/
theorem scaled_remainder_sq_le_sixth (v : Fin 4 → SU2) {β : ℝ} (hβ : 0 < β) :
    (β*SU2WilsonBlockIntegration.potential (holonomy v) -
      (β/4)*matrixSquare (linearPlaquette v))^2 ≤
      (74529/β)*∑ i : Fin 4, (β*‖increment (v i)‖^2)^3 := by
  let a (i:Fin 4) := ‖increment (v i)‖^2
  let r := Real.sqrt (∑ i, a i)
  have ha (i:Fin 4) : 0 ≤ a i := sq_nonneg _
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = ∑ i, a i := Real.sq_sqrt hs
  have hv (i:Fin 4) : ‖increment (v i)‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [hr2]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  have h := potential_quadratic_remainder_global v hr hv
  have hsq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ (273/4:ℝ)*r^3 by positivity)).mpr h
  rw [sq_abs] at hsq
  have hj := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := a) (fun i _ => ha i) 2
  norm_num only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,Nat.reduceAdd] at hj
  have hr6 : r^6 = (∑ i, a i)^3 := by rw [← hr2]; ring
  have hu : (SU2WilsonBlockIntegration.potential (holonomy v) -
      (1/4:ℝ)*matrixSquare (linearPlaquette v))^2 ≤ 74529*∑ i, a i^3 := by
    nlinarith [show ((273/4:ℝ)*r^3)^2=(74529/16:ℝ)*r^6 by ring]
  have he : (β*SU2WilsonBlockIntegration.potential (holonomy v) -
      (β/4)*matrixSquare (linearPlaquette v))^2 =
      β^2*(SU2WilsonBlockIntegration.potential (holonomy v) -
        (1/4:ℝ)*matrixSquare (linearPlaquette v))^2 := by ring
  rw [he]
  calc
    _ ≤ β^2*(74529*∑ i, a i^3) := mul_le_mul_of_nonneg_left hu (sq_nonneg β)
    _ = _ := by
      simp only [mul_pow,← Finset.mul_sum]
      dsimp [a]
      field_simp

section MomentComparison
open SU2WilsonBlockPilot

theorem quadratic_le_link_squares (v : Fin 4 → SU2) :
    (1/4:ℝ)*matrixSquare (linearPlaquette v)≤∑ i,‖increment (v i)‖^2 := by
  have hn : ‖linearPlaquette v‖≤‖increment (v 0)‖+‖increment (v 1)‖+
      ‖increment (v 2)‖+‖increment (v 3)‖ := by
    unfold linearPlaquette
    linarith [norm_add_le (increment (v 0)) (increment (v 1)),
      norm_sub_le (increment (v 0)+increment (v 1)) (increment (v 2)),
      norm_sub_le (increment (v 0)+increment (v 1)-increment (v 2)) (increment (v 3))]
  have hs := pow_le_pow_left₀ (norm_nonneg (linearPlaquette v)) hn 2
  rw [← norm_sq_eq_matrixSquare]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at ⊢
  change (1/4:ℝ)*‖linearPlaquette v‖^2 ≤ ‖increment (v 0)‖^2+
    (‖increment (v 1)‖^2+(‖increment (v 2)‖^2+(‖increment (v 3)‖^2+0)))
  nlinarith [sq_nonneg (‖increment (v 0)‖-‖increment (v 1)‖),
    sq_nonneg (‖increment (v 0)‖-‖increment (v 2)‖),
    sq_nonneg (‖increment (v 0)‖-‖increment (v 3)‖),
    sq_nonneg (‖increment (v 1)‖-‖increment (v 2)‖),
    sq_nonneg (‖increment (v 1)‖-‖increment (v 3)‖),
    sq_nonneg (‖increment (v 2)‖-‖increment (v 3)‖)]
end MomentComparison

end LocalRemainder

end Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock
