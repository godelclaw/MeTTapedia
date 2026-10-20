import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
/-!
# Covariant curvature identities for Wilson fields

The actual SU(2) plaquette variable is its imaginary quaternion part.
Forward link transport and its exact counting adjoint define the exterior
curvature difference and divergence. The divergence is the Wilson force
already identified with the ordered left-link derivative of the action.

The finite lattice Hodge identity retains twelve signed transport
commutators. Each is exactly the adjoint action of a transported inverse
plaquette minus the identity. Its linear curvature commutator has a
quartic remainder. For the actual Wilson curvature, the complete signed
identity has error between `-32 * Q` and `896 * Q`, where `Q` is the sum
of squared Wilson plaquette potentials. The ordered Bianchi defect has
squared energy at most `864 * Q`. Every constant precedes volume and
field; no small-field premise or gauge choice is imposed.

The cubic term retains the backward plaquette frame and the transported
third curvature factor. It is not a commuting-color replacement or a
continuum formula with its lattice contacts suppressed. These identities
do not assert polar-block monotonicity, a uniform history barrier or a
comparison of integrated free energies.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
noncomputable section
open Finset
open scoped Quaternion Classical InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation

abbrev Field (n : ℕ) := Site 4 n → ℍ

def pairing {n : ℕ} (f g : Field n) : ℝ := ∑x,inner ℝ (f x) (g x)
def energy {n : ℕ} (f : Field n) : ℝ := ∑x,‖f x‖^2

lemma pairing_self {n : ℕ} (f : Field n) : pairing f f=energy f := by
  simp only [pairing,energy,real_inner_self_eq_norm_sq]

lemma pairing_comm {n : ℕ} (f g : Field n) : pairing f g=pairing g f := by
  simp only [pairing,real_inner_comm]

lemma pairing_add_left {n : ℕ} (f g h : Field n) :
    pairing (f+g) h=pairing f h+pairing g h := by
  simp only [pairing,Pi.add_apply,inner_add_left,sum_add_distrib]

lemma pairing_add_right {n : ℕ} (f g h : Field n) :
    pairing f (g+h)=pairing f g+pairing f h := by
  simp only [pairing,Pi.add_apply,inner_add_right,sum_add_distrib]

lemma pairing_sub_left {n : ℕ} (f g h : Field n) :
    pairing (f-g) h=pairing f h-pairing g h := by
  simp only [pairing,Pi.sub_apply,inner_sub_left,sum_sub_distrib]

lemma pairing_sub_right {n : ℕ} (f g h : Field n) :
    pairing f (g-h)=pairing f g-pairing f h := by
  simp only [pairing,Pi.sub_apply,inner_sub_right,sum_sub_distrib]

lemma energy_add {n : ℕ} (f g : Field n) :
    energy (f+g)=energy f+energy g+2*pairing f g := by
  simp only [energy,Pi.add_apply,norm_add_sq_real,sum_add_distrib,pairing,←mul_sum]
  ring

lemma energy_sub {n : ℕ} (f g : Field n) :
    energy (f-g)=energy f+energy g-2*pairing f g := by
  simp only [energy,Pi.sub_apply,norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,pairing,←mul_sum]
  ring

lemma energy_neg {n : ℕ} (f : Field n) : energy (-f)=energy f := by
  simp only [energy,Pi.neg_apply,norm_neg]

def forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) : Field n := fun x =>
  quaternion (U (x,μ))*f (x+step μ)*star (quaternion (U (x,μ)))

def backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) : Field n := fun x =>
  star (quaternion (U (x-step μ,μ)))*f (x-step μ)*quaternion (U (x-step μ,μ))

lemma conjugate_inner (q f g : ℍ) :
    inner ℝ (q*f*star q) g=inner ℝ f (star q*g*q) := by
  simp only [Quaternion.inner_def,star_mul,star_star]
  have h := real_mul_cycle q (f*star q*star g)
  simpa only [mul_assoc] using h

lemma forward_add {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f g : Field n) :
    forward U μ (f+g)=forward U μ f+forward U μ g := by
  funext x
  simp only [forward,Pi.add_apply,mul_add,add_mul]

lemma forward_sub {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f g : Field n) :
    forward U μ (f-g)=forward U μ f-forward U μ g := by
  funext x
  simp only [forward,Pi.sub_apply,mul_sub,sub_mul]

lemma backward_sub {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f g : Field n) :
    backward U μ (f-g)=backward U μ f-backward U μ g := by
  funext x
  simp only [backward,Pi.sub_apply,mul_sub,sub_mul]

lemma forward_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    forward U μ (backward U μ f)=f := by
  funext x
  simp only [forward,backward,add_sub_cancel_right]
  have hu := Quaternion.self_mul_star (quaternion (U (x,μ)))
  rw [normSq_quaternion] at hu
  calc
    _=(quaternion (U (x,μ))*star (quaternion (U (x,μ))))*f x*
      (quaternion (U (x,μ))*star (quaternion (U (x,μ)))) := by noncomm_ring
    _=f x := by rw [hu];simp

lemma backward_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    backward U μ (forward U μ f)=f := by
  funext x
  simp only [forward,backward,sub_add_cancel]
  have hu := Quaternion.star_mul_self (quaternion (U (x-step μ,μ)))
  rw [normSq_quaternion] at hu
  calc
    _=(star (quaternion (U (x-step μ,μ)))*quaternion (U (x-step μ,μ)))*f x*
      (star (quaternion (U (x-step μ,μ)))*quaternion (U (x-step μ,μ))) := by noncomm_ring
    _=f x := by rw [hu];simp

lemma pairing_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f g : Field n) :
    pairing (forward U μ f) g=pairing f (backward U μ g) := by
  have ht := Equiv.sum_comp (Equiv.addRight (step (n:=n) μ))
    (fun x : Site 4 n => inner ℝ (f x) (backward U μ g x))
  rw [pairing,pairing,←ht]
  apply sum_congr rfl
  intro x _
  simp only [forward,backward,Equiv.coe_addRight,add_sub_cancel_right]
  exact conjugate_inner _ _ _

lemma pairing_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f g : Field n) :
    pairing (backward U μ f) g=pairing f (forward U μ g) := by
  rw [pairing_comm,←pairing_forward,pairing_comm]

def plus {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) : Field n := forward U μ f-f
def minus {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) : Field n := backward U μ f-f

lemma energy_minus {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    energy (minus U μ f)=energy (plus U μ f) := by
  rw [minus,plus,←pairing_self,←pairing_self]
  simp only [pairing_sub_left,pairing_sub_right,pairing_backward,pairing_forward,
    forward_backward,backward_forward]
  ring

def mixed {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f g : Field n) : ℝ :=
  pairing f (forward U μ (backward U ν g)-backward U ν (forward U μ g))

lemma mixed_eq {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f g : Field n) :
    mixed U μ ν f g=pairing (minus U μ f) (minus U ν g)-
      pairing (plus U ν f) (plus U μ g) := by
  simp only [mixed,plus,minus,pairing_sub_left,pairing_sub_right,
    pairing_backward,pairing_forward]
  ring

abbrev Form (n : ℕ) := Fin 6 → Field n

def exterior {n : ℕ} (U : Link 4 n → SU2) (F : Form n) : Fin 4 → Field n :=
  ![plus U 0 (F 3)-plus U 1 (F 1)+plus U 2 (F 0),
    plus U 0 (F 4)-plus U 1 (F 2)+plus U 3 (F 0),
    plus U 0 (F 5)-plus U 2 (F 2)+plus U 3 (F 1),
    plus U 1 (F 5)-plus U 2 (F 4)+plus U 3 (F 3)]

def divergence {n : ℕ} (U : Link 4 n → SU2) (F : Form n) : Fin 4 → Field n :=
  ![-(minus U 1 (F 0)+minus U 2 (F 1)+minus U 3 (F 2)),
    minus U 0 (F 0)-minus U 2 (F 3)-minus U 3 (F 4),
    minus U 0 (F 1)+minus U 1 (F 3)-minus U 3 (F 5),
    minus U 0 (F 2)+minus U 1 (F 4)+minus U 2 (F 5)]

/-- All four forward covariant derivatives of the six plane components. -/
def gradientEnergy {n : ℕ} (U : Link 4 n → SU2) (F : Form n) : ℝ :=
  ∑μ : Fin 4,(energy (plus U μ (F 0))+energy (plus U μ (F 1))+
    energy (plus U μ (F 2))+energy (plus U μ (F 3))+
    energy (plus U μ (F 4))+energy (plus U μ (F 5)))

/-- The twelve signed commutators in the exact counting Hodge identity. -/
def commutatorEnergy {n : ℕ} (U : Link 4 n → SU2) (F : Form n) : ℝ :=
  mixed U 1 2 (F 0) (F 1)+mixed U 1 3 (F 0) (F 2)+mixed U 2 3 (F 1) (F 2)-
  mixed U 0 2 (F 0) (F 3)-mixed U 0 3 (F 0) (F 4)+mixed U 2 3 (F 3) (F 4)+
  mixed U 0 1 (F 1) (F 3)-mixed U 0 3 (F 1) (F 5)-mixed U 1 3 (F 3) (F 5)+
  mixed U 0 1 (F 2) (F 4)+mixed U 0 2 (F 2) (F 5)+mixed U 1 2 (F 4) (F 5)

/-- Exact for any six quaternion fields in the actual link background. -/
theorem hodge_identity {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    (∑i : Fin 4,energy (exterior U F i))+(∑i : Fin 4,energy (divergence U F i))=
      gradientEnergy U F+2*commutatorEnergy U F := by
  simp only [Fin.sum_univ_four,exterior,divergence,gradientEnergy,commutatorEnergy,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
    energy_add,energy_sub,energy_neg,pairing_add_left,pairing_sub_left,
    energy_minus,mixed_eq]
  simp only [pairing_comm]
  ring

lemma conjugate_im (q p : ℍ) : (q*p*star q).im=q*p.im*star q := by
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

lemma quaternion_conjugate_im (g q : SU2) :
    (quaternion (g*q*g⁻¹)).im=quaternion g*(quaternion q).im*star (quaternion g) := by
  rw [quaternion_mul,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,conjugate_im]


/-- Actual imaginary plaquette holonomies, in the order 01, 02, 03, 12, 13, 23. -/
def curvature {n : ℕ} (U : Link 4 n → SU2) : Form n :=
  ![(fun x => (quaternion (faceAlong U x 0 1)).im),
    (fun x => (quaternion (faceAlong U x 0 2)).im),
    (fun x => (quaternion (faceAlong U x 0 3)).im),
    (fun x => (quaternion (faceAlong U x 1 2)).im),
    (fun x => (quaternion (faceAlong U x 1 3)).im),
    (fun x => (quaternion (faceAlong U x 2 3)).im)]

lemma faceAlong_self {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ : Fin 4) :
    faceAlong U x μ μ=1 := by unfold faceAlong;group

lemma faceAlong_periodic {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    faceAlong U x μ ν=WilsonBlockGauge.Periodic.face U x μ ν := by
  simp only [WilsonBlockGauge.Periodic.face,WilsonBlockGauge.Periodic.next_eq_step,faceAlong]

lemma skew_eq_im (q : ℍ) : WilsonBianchi.skew q=q.im := by
  apply Quaternion.ext <;> simp [WilsonBianchi.skew] <;> ring

lemma plus_face {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν δ : Fin 4) :
    plus U δ (fun y => (quaternion (faceAlong U y μ ν)).im) x=
      covariantCurvatureDifference U x μ ν δ := by
  simp only [plus,forward,Pi.sub_apply,covariantCurvatureDifference,quaternion_conjugate_im]

lemma minus_face {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν δ : Fin 4) :
    minus U δ (fun y => (quaternion (faceAlong U y μ ν)).im) x=
      -backwardCurvatureDifference U x μ ν δ := by
  have he : (U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ)=
      (U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*((U (x-step δ,δ))⁻¹)⁻¹ := by group
  simp only [minus,backward,Pi.sub_apply,backwardCurvatureDifference,he,
    quaternion_conjugate_im,SU2WilsonAveragedLinearization.quaternion_inv_star,star_star]
  abel

lemma backwardCurvatureDifference_self {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ δ : Fin 4) :
    backwardCurvatureDifference U x μ μ δ=0 := by
  simp only [backwardCurvatureDifference,faceAlong_self,mul_one,inv_mul_cancel,
    quaternion_one,Quaternion.im_one,sub_self]

lemma wilsonForce_full {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ : Fin 4) :
    wilsonForce U (x,μ)=∑ν : Fin 4,backwardCurvatureDifference U x μ ν ν := by
  rw [wilsonForce,Finset.sum_erase_eq_sub (mem_univ μ),backwardCurvatureDifference_self,sub_zero]

def planeAxes : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

lemma minus_curvature {n : ℕ} (U : Link 4 n → SU2) (δ : Fin 4) (i : Fin 6) :
    minus U δ (curvature U i)=fun x=> -backwardCurvatureDifference U x (planeAxes i).1 (planeAxes i).2 δ := by
  funext x
  fin_cases i
  · convert! minus_face U x 0 1 δ using 1
  · convert! minus_face U x 0 2 δ using 1
  · convert! minus_face U x 0 3 δ using 1
  · convert! minus_face U x 1 2 δ using 1
  · convert! minus_face U x 1 3 δ using 1
  · convert! minus_face U x 2 3 δ using 1

theorem divergence_curvature {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (x : Site 4 n) :
    divergence U (curvature U) μ x=wilsonForce U (x,μ) := by
  fin_cases μ
  case' «0» => change divergence U (curvature U) (0 : Fin 4) x=wilsonForce U (x,0)
  case' «1» => change divergence U (curvature U) (1 : Fin 4) x=wilsonForce U (x,1)
  case' «2» => change divergence U (curvature U) (2 : Fin 4) x=wilsonForce U (x,2)
  case' «3» => change divergence U (curvature U) (3 : Fin 4) x=wilsonForce U (x,3)
  all_goals rw [wilsonForce_full,Fin.sum_univ_four]
  all_goals simp only [divergence,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,
    minus_curvature,planeAxes,backwardCurvatureDifference_self,zero_add,add_zero]
  all_goals
    try rw [backwardCurvatureDifference_swap U x 0 1]
    try rw [backwardCurvatureDifference_swap U x 0 2]
    try rw [backwardCurvatureDifference_swap U x 0 3]
    try rw [backwardCurvatureDifference_swap U x 1 2]
    try rw [backwardCurvatureDifference_swap U x 1 3]
    try rw [backwardCurvatureDifference_swap U x 2 3]
    abel_nf

lemma bianchi_eq_difference {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν ρ : Fin 4) :
    plus U μ (fun y => (quaternion (faceAlong U y ν ρ)).im) x-
      plus U ν (fun y => (quaternion (faceAlong U y μ ρ)).im) x+
      plus U ρ (fun y => (quaternion (faceAlong U y μ ν)).im) x=
        -WilsonBianchi.covariantDefect U x μ ν ρ := by
  simp only [WilsonBianchi.covariantDefect,Fin.sum_univ_succ,Fin.sum_univ_zero,
    WilsonBianchi.orientedFaces,Matrix.cons_val_zero,Matrix.cons_val_succ,
    skew_eq_im,
    SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star,
    quaternion_conjugate_im,plus,forward,Pi.sub_apply,←faceAlong_periodic,
    WilsonBlockGauge.Periodic.next_eq_step]
  abel

def triple (i : Fin 4) : Fin 3 → Fin 4 := ![![0,1,2],![0,1,3],![0,2,3],![1,2,3]] i

theorem exterior_curvature {n : ℕ} (U : Link 4 n → SU2) (i : Fin 4) (x : Site 4 n) :
    exterior U (curvature U) i x=
      -WilsonBianchi.covariantDefect U x (triple i 0) (triple i 1) (triple i 2) := by
  fin_cases i <;> norm_num only [exterior,curvature,triple,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Pi.add_apply,Pi.sub_apply]
  all_goals exact bianchi_eq_difference U x _ _ _

def bianchiEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ :=
  ∑i : Fin 4,∑x : Site 4 n,
    ‖WilsonBianchi.covariantDefect U x (triple i 0) (triple i 1) (triple i 2)‖^2

/-- The divergence and compatibility terms are the actual Wilson force
and the six-face ordered lattice Bianchi defect. -/
theorem wilson_hodge_identity {n : ℕ} (U : Link 4 n → SU2) :
    bianchiEnergy U+wilsonForceEnergy U=
      gradientEnergy U (curvature U)+2*commutatorEnergy U (curvature U) := by
  have h := hodge_identity U (curvature U)
  have he : (∑i : Fin 4,energy (exterior U (curvature U) i))=bianchiEnergy U := by
    simp only [energy,bianchiEnergy,exterior_curvature,norm_neg]
  have hd : (∑i : Fin 4,energy (divergence U (curvature U) i))=wilsonForceEnergy U := by
    simp only [energy,divergence_curvature,wilsonForceEnergy,Fintype.sum_prod_type]
    exact sum_comm
  rwa [he,hd] at h

lemma adjoint_linear_error (q : SU2) (v : ℍ) :
    quaternion q*v*star (quaternion q)-v-
      ((quaternion q).im*v-v*(quaternion q).im)=
        (quaternion q-1)*v*(star (quaternion q)-1)-
          (2*SU2WilsonBlockIntegration.potential q) • v := by
  apply Quaternion.ext <;>
    simp [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

lemma norm_adjoint_linear_error_le (q : SU2) (v : ℍ) :
    ‖quaternion q*v*star (quaternion q)-v-
      ((quaternion q).im*v-v*(quaternion q).im)‖≤
        4*SU2WilsonBlockIntegration.potential q*‖v‖ := by
  rw [adjoint_linear_error]
  have hs : ‖star (quaternion q)-1‖=‖quaternion q-1‖ := by
    calc
      _=‖star (quaternion q-1)‖ := by rw [star_sub,star_one]
      _=_ := Quaternion.norm_star _
  calc
    _ ≤ ‖(quaternion q-1)*v*(star (quaternion q)-1)‖+
      ‖(2*SU2WilsonBlockIntegration.potential q) • v‖ := norm_sub_le _ _
    _ = 4*SU2WilsonBlockIntegration.potential q*‖v‖ := by
      rw [norm_mul,norm_mul,hs,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num) (SU2WilsonBlockIntegration.potential_bounds q).1)]
      have h := norm_quaternion_sub_one_sq q
      calc
        _=‖quaternion q-1‖^2*‖v‖+2*SU2WilsonBlockIntegration.potential q*‖v‖ := by ring
        _=_ := by rw [h];ring

def quarticEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ :=
  ∑p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))^2

def planeQuartic {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) : ℝ :=
  ∑x : Site 4 n,SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)^2

lemma quarticEnergy_eq_planes {n : ℕ} (U : Link 4 n → SU2) :
    quarticEnergy U=planeQuartic U 0 1+planeQuartic U 0 2+planeQuartic U 0 3+
      planeQuartic U 1 2+planeQuartic U 1 3+planeQuartic U 2 3 := by
  unfold quarticEnergy
  simp_rw [←faceAlong_eq_holonomy]
  rw [Fintype.sum_prod_type,sum_comm,WilsonMaxwellBlock.PathBlock.sum_plane_four]
  rfl

lemma bianchi_squared_at {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν ρ : Fin 4) :
    ‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2≤
      216*∑i : Fin 6,SU2WilsonBlockIntegration.potential (WilsonBianchi.orientedFaces U x μ ν ρ i)^2 := by
  let q := WilsonBianchi.orientedFaces U x μ ν ρ
  have h := WilsonBianchi.skew_face_sum_le q (WilsonBianchi.product_orientedFaces U x μ ν ρ)
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin 6 => SU2WilsonBlockIntegration.potential (q i))
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hs
  have hn : 0≤∑i : Fin 6,SU2WilsonBlockIntegration.potential (q i) :=
    sum_nonneg (fun i _ => (SU2WilsonBlockIntegration.potential_bounds _).1)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤6*∑i : Fin 6,SU2WilsonBlockIntegration.potential (q i))).mpr h
  change ‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2≤_ at hsq
  change _≤216*∑i : Fin 6,SU2WilsonBlockIntegration.potential (q i)^2
  nlinarith only [hs,hsq]

lemma orientedFaces_squared_sum {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν ρ : Fin 4) :
    (∑i : Fin 6,SU2WilsonBlockIntegration.potential (WilsonBianchi.orientedFaces U x μ ν ρ i)^2)=
      SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)^2+
      SU2WilsonBlockIntegration.potential (faceAlong U (x+step ν) μ ρ)^2+
      SU2WilsonBlockIntegration.potential (faceAlong U x ν ρ)^2+
      SU2WilsonBlockIntegration.potential (faceAlong U (x+step ρ) μ ν)^2+
      SU2WilsonBlockIntegration.potential (faceAlong U x μ ρ)^2+
      SU2WilsonBlockIntegration.potential (faceAlong U (x+step μ) ν ρ)^2 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,WilsonBianchi.orientedFaces,
    Matrix.cons_val_zero,Matrix.cons_val_succ,WilsonBianchi.potential_inverse,
    WilsonBianchi.potential_conjugate,←faceAlong_periodic,WilsonBlockGauge.Periodic.next_eq_step]
  ring

lemma sum_planeQuartic_shift {n : ℕ} (U : Link 4 n → SU2) (μ ν δ : Fin 4) :
    (∑x : Site 4 n,SU2WilsonBlockIntegration.potential (faceAlong U (x+step δ) μ ν)^2)=planeQuartic U μ ν := by
  exact Equiv.sum_comp (Equiv.addRight (step δ)) (fun x : Site 4 n=>SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)^2)

lemma bianchi_squared_sum {n : ℕ} (U : Link 4 n → SU2) (μ ν ρ : Fin 4) :
    (∑x : Site 4 n,‖WilsonBianchi.covariantDefect U x μ ν ρ‖^2)≤
      432*(planeQuartic U μ ν+planeQuartic U μ ρ+planeQuartic U ν ρ) := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n))) => bianchi_squared_at U x μ ν ρ)
  simp only [orientedFaces_squared_sum,sum_add_distrib,←mul_sum,sum_planeQuartic_shift] at h
  change _≤216*(planeQuartic U μ ν+planeQuartic U μ ρ+planeQuartic U ν ρ+
    planeQuartic U μ ν+planeQuartic U μ ρ+planeQuartic U ν ρ) at h
  linarith only [h]

/-- No admissibility premise: the finite Bianchi error is quartic. -/
theorem bianchiEnergy_le_quartic {n : ℕ} (U : Link 4 n → SU2) :
    bianchiEnergy U≤864*quarticEnergy U := by
  have h0 := bianchi_squared_sum U 0 1 2
  have h1 := bianchi_squared_sum U 0 1 3
  have h2 := bianchi_squared_sum U 0 2 3
  have h3 := bianchi_squared_sum U 1 2 3
  rw [quarticEnergy_eq_planes]
  norm_num only [bianchiEnergy,Fin.sum_univ_four,triple,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  linarith only [h0,h1,h2,h3]

theorem wilson_hodge_remainder {n : ℕ} (U : Link 4 n → SU2) :
    0≤gradientEnergy U (curvature U)+2*commutatorEnergy U (curvature U)-wilsonForceEnergy U ∧
    gradientEnergy U (curvature U)+2*commutatorEnergy U (curvature U)-wilsonForceEnergy U≤
      864*quarticEnergy U := by
  have he := wilson_hodge_identity U
  have hn : 0≤bianchiEnergy U := sum_nonneg (fun _ _ => sum_nonneg (fun _ _=>sq_nonneg _))
  have hb := bianchiEnergy_le_quartic U
  constructor <;> linarith only [he,hn,hb]

def backwardFace {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) : SU2 :=
  (U (x-step ν,ν))⁻¹*(faceAlong U (x-step ν) μ ν)⁻¹*U (x-step ν,ν)

lemma potential_backwardFace {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    SU2WilsonBlockIntegration.potential (backwardFace U x μ ν)=
      SU2WilsonBlockIntegration.potential (faceAlong U (x-step ν) μ ν) := by
  have h : backwardFace U x μ ν=(U (x-step ν,ν))⁻¹*(faceAlong U (x-step ν) μ ν)⁻¹*
      ((U (x-step ν,ν))⁻¹)⁻¹ := by unfold backwardFace;group
  rw [h,WilsonBianchi.potential_conjugate,WilsonBianchi.potential_inverse]

/-- The transport commutator is an actual transported plaquette action. -/
theorem transport_commutator {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (g : Field n) (x : Site 4 n) :
    forward U μ (backward U ν g) x-backward U ν (forward U μ g) x=
      quaternion (backwardFace U x μ ν)*(backward U ν (forward U μ g) x)*
        star (quaternion (backwardFace U x μ ν))-backward U ν (forward U μ g) x := by
  let A : SU2 := U (x,μ)*(U (x+step μ-step ν,ν))⁻¹
  let B : SU2 := (U (x-step ν,ν))⁻¹*U (x-step ν,μ)
  have hxy : x+step μ-step ν=x-step ν+step μ := by abel
  have hg : backwardFace U x μ ν*B=A := by
    dsimp only [backwardFace,B,A,faceAlong]
    rw [sub_add_cancel,hxy]
    group
  have hA : forward U μ (backward U ν g) x=
      quaternion A*g (x-step ν+step μ)*star (quaternion A) := by
    simp only [forward,backward,A,hxy,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star,star_mul,star_star]
    noncomm_ring
  have hB : backward U ν (forward U μ g) x=
      quaternion B*g (x-step ν+step μ)*star (quaternion B) := by
    simp only [forward,backward,B,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star,star_mul,star_star]
    noncomm_ring
  rw [hA,hB,←hg,quaternion_mul,star_mul]
  noncomm_ring

lemma norm_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    ‖forward U μ f x‖=‖f (x+step μ)‖ := by
  simp only [forward,norm_mul,Quaternion.norm_star,norm_quaternion,one_mul,mul_one]

lemma norm_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    ‖backward U μ f x‖=‖f (x-step μ)‖ := by
  simp only [backward,norm_mul,Quaternion.norm_star,norm_quaternion,one_mul,mul_one]

def fourthEnergy {n : ℕ} (f : Field n) : ℝ := ∑x,‖f x‖^4

lemma fourthEnergy_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    fourthEnergy (forward U μ f)=fourthEnergy f := by
  simp only [fourthEnergy,norm_forward]
  exact Equiv.sum_comp (Equiv.addRight (step μ)) (fun x : Site 4 n=>‖f x‖^4)

lemma fourthEnergy_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : Field n) :
    fourthEnergy (backward U μ f)=fourthEnergy f := by
  simp only [fourthEnergy,norm_backward]
  simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight (-step μ)) (fun x : Site 4 n=>‖f x‖^4)

def curvatureTriple {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f g : Field n) : ℝ :=
  ∑x : Site 4 n,inner ℝ (f x)
    ((quaternion (backwardFace U x μ ν)).im*(backward U ν (forward U μ g) x)-
      (backward U ν (forward U μ g) x)*(quaternion (backwardFace U x μ ν)).im)

lemma young_curvature {a : ℝ} (ha : 0≤a) (u v : ℝ) :
    4*a*u*v≤4*a^2+(1/2:ℝ)*u^4+(1/2:ℝ)*v^4 := by
  have h := mul_nonneg ha (sq_nonneg (u-v))
  nlinarith only [h,sq_nonneg (u^2-2*a),sq_nonneg (v^2-2*a)]

lemma adjoint_inner_remainder_le (q : SU2) (f g : ℍ) :
    |inner ℝ f (quaternion q*g*star (quaternion q)-g)-
      inner ℝ f ((quaternion q).im*g-g*(quaternion q).im)|≤
      4*SU2WilsonBlockIntegration.potential q^2+(1/2:ℝ)*‖f‖^4+(1/2:ℝ)*‖g‖^4 := by
  rw [←inner_sub_right]
  calc
    _ ≤ ‖f‖*‖quaternion q*g*star (quaternion q)-g-((quaternion q).im*g-g*(quaternion q).im)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖f‖*(4*SU2WilsonBlockIntegration.potential q*‖g‖) :=
      mul_le_mul_of_nonneg_left (norm_adjoint_linear_error_le q g) (norm_nonneg f)
    _ ≤ _ := by
      nlinarith only [young_curvature (SU2WilsonBlockIntegration.potential_bounds q).1 ‖f‖ ‖g‖]

theorem mixed_curvatureTriple_remainder {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (f g : Field n) :
    |mixed U μ ν f g-curvatureTriple U μ ν f g|≤
      4*planeQuartic U μ ν+(1/2:ℝ)*fourthEnergy f+(1/2:ℝ)*fourthEnergy g := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n))) =>
    adjoint_inner_remainder_le (backwardFace U x μ ν) (f x) (backward U ν (forward U μ g) x))
  have he : mixed U μ ν f g-curvatureTriple U μ ν f g=
      ∑x : Site 4 n,(inner ℝ (f x) (quaternion (backwardFace U x μ ν)*(backward U ν (forward U μ g) x)*
        star (quaternion (backwardFace U x μ ν))-backward U ν (forward U μ g) x)-
        inner ℝ (f x) ((quaternion (backwardFace U x μ ν)).im*(backward U ν (forward U μ g) x)-
          (backward U ν (forward U μ g) x)*(quaternion (backwardFace U x μ ν)).im)) := by
    simp only [mixed,pairing,Pi.sub_apply,transport_commutator,curvatureTriple,sum_sub_distrib]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hshift : (∑x : Site 4 n,SU2WilsonBlockIntegration.potential (backwardFace U x μ ν)^2)=planeQuartic U μ ν := by
    calc
      _=∑x : Site 4 n,SU2WilsonBlockIntegration.potential (faceAlong U (x-step ν) μ ν)^2 :=
        sum_congr rfl (fun x _=>congrArg (fun r : ℝ=>r^2) (potential_backwardFace U x μ ν))
      _=planeQuartic U μ ν := by
        simpa only [sub_eq_add_neg,Equiv.coe_addRight,planeQuartic] using
          Equiv.sum_comp (Equiv.addRight (-step ν))
            (fun x : Site 4 n=>SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)^2)
  have hF : (∑x : Site 4 n,‖f x‖^4)=fourthEnergy f := rfl
  have hG : (∑x : Site 4 n,‖backward U ν (forward U μ g) x‖^4)=fourthEnergy g := by
    change fourthEnergy (backward U ν (forward U μ g))=fourthEnergy g
    rw [fourthEnergy_backward,fourthEnergy_forward]
  simp only [sum_add_distrib,←mul_sum] at h
  rw [hshift,hF,hG] at h
  exact h

/-- Signed curvature triples with their exact backward plaquette and
third-factor transport frames retained. -/
def cubicEnergy {n : ℕ} (U : Link 4 n → SU2) (F : Form n) : ℝ :=
  curvatureTriple U 1 2 (F 0) (F 1)+curvatureTriple U 1 3 (F 0) (F 2)+curvatureTriple U 2 3 (F 1) (F 2)-
  curvatureTriple U 0 2 (F 0) (F 3)-curvatureTriple U 0 3 (F 0) (F 4)+curvatureTriple U 2 3 (F 3) (F 4)+
  curvatureTriple U 0 1 (F 1) (F 3)-curvatureTriple U 0 3 (F 1) (F 5)-curvatureTriple U 1 3 (F 3) (F 5)+
  curvatureTriple U 0 1 (F 2) (F 4)+curvatureTriple U 0 2 (F 2) (F 5)+curvatureTriple U 1 2 (F 4) (F 5)

private lemma sum_six (f : Fin 6 → ℝ) : ∑i,f i=f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+(f 3+(f 4+f 5))))=_
  ring

theorem commutator_cubic_remainder {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    |commutatorEnergy U F-cubicEnergy U F|≤8*quarticEnergy U+2*∑i : Fin 6,fourthEnergy (F i) := by
  have h0 := abs_le.mp (mixed_curvatureTriple_remainder U 1 2 (F 0) (F 1))
  have h1 := abs_le.mp (mixed_curvatureTriple_remainder U 1 3 (F 0) (F 2))
  have h2 := abs_le.mp (mixed_curvatureTriple_remainder U 2 3 (F 1) (F 2))
  have h3 := abs_le.mp (mixed_curvatureTriple_remainder U 0 2 (F 0) (F 3))
  have h4 := abs_le.mp (mixed_curvatureTriple_remainder U 0 3 (F 0) (F 4))
  have h5 := abs_le.mp (mixed_curvatureTriple_remainder U 2 3 (F 3) (F 4))
  have h6 := abs_le.mp (mixed_curvatureTriple_remainder U 0 1 (F 1) (F 3))
  have h7 := abs_le.mp (mixed_curvatureTriple_remainder U 0 3 (F 1) (F 5))
  have h8 := abs_le.mp (mixed_curvatureTriple_remainder U 1 3 (F 3) (F 5))
  have h9 := abs_le.mp (mixed_curvatureTriple_remainder U 0 1 (F 2) (F 4))
  have h10 := abs_le.mp (mixed_curvatureTriple_remainder U 0 2 (F 2) (F 5))
  have h11 := abs_le.mp (mixed_curvatureTriple_remainder U 1 2 (F 4) (F 5))
  rw [quarticEnergy_eq_planes,sum_six]
  unfold commutatorEnergy cubicEnergy
  apply abs_le.mpr
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,
    h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2]

lemma norm_im_fourth_le (q : SU2) :
    ‖(quaternion q).im‖^4≤4*SU2WilsonBlockIntegration.potential q^2 := by
  have h := WilsonBianchi.norm_skew_potential q
  rw [skew_eq_im] at h
  have hh : ‖(quaternion q).im‖^2≤2*SU2WilsonBlockIntegration.potential q := by
    nlinarith only [h,sq_nonneg (SU2WilsonBlockIntegration.potential q)]
  have hs := (sq_le_sq₀ (sq_nonneg ‖(quaternion q).im‖)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (SU2WilsonBlockIntegration.potential_bounds q).1)).mpr hh
  norm_num only [←pow_mul,mul_pow] at hs
  exact hs

lemma curvature_eq {n : ℕ} (U : Link 4 n → SU2) (i : Fin 6) (x : Site 4 n) :
    curvature U i x=(quaternion (faceAlong U x (planeAxes i).1 (planeAxes i).2)).im := by
  fin_cases i <;> rfl

lemma fourthEnergy_curvature_le {n : ℕ} (U : Link 4 n → SU2) (i : Fin 6) :
    fourthEnergy (curvature U i)≤4*planeQuartic U (planeAxes i).1 (planeAxes i).2 := by
  have h := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n))) =>
    norm_im_fourth_le (faceAlong U x (planeAxes i).1 (planeAxes i).2))
  simpa only [fourthEnergy,curvature_eq,←mul_sum,planeQuartic] using h

theorem sum_fourthEnergy_curvature_le {n : ℕ} (U : Link 4 n → SU2) :
    (∑i : Fin 6,fourthEnergy (curvature U i))≤4*quarticEnergy U := by
  have h := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6))) =>fourthEnergy_curvature_le U i)
  rw [←mul_sum] at h
  have he : (∑i : Fin 6,planeQuartic U (planeAxes i).1 (planeAxes i).2)=quarticEnergy U := by
    rw [sum_six,quarticEnergy_eq_planes]
    rfl
  rwa [he] at h

theorem wilson_commutator_cubic_remainder {n : ℕ} (U : Link 4 n → SU2) :
    |commutatorEnergy U (curvature U)-cubicEnergy U (curvature U)|≤16*quarticEnergy U := by
  have h := commutator_cubic_remainder U (curvature U)
  have hf := sum_fourthEnergy_curvature_le U
  linarith only [h,hf]

/-- All fields and volumes. The scalar normalization is the Wilson
potential `1 - Re(q)`, and the Lie curvature is `Im(q)`. -/
theorem wilson_weitzenbock_remainder {n : ℕ} (U : Link 4 n → SU2) :
    -32*quarticEnergy U≤gradientEnergy U (curvature U)+2*cubicEnergy U (curvature U)-wilsonForceEnergy U ∧
    gradientEnergy U (curvature U)+2*cubicEnergy U (curvature U)-wilsonForceEnergy U≤896*quarticEnergy U := by
  have h := abs_le.mp (wilson_commutator_cubic_remainder U)
  have he := wilson_hodge_identity U
  have hb := bianchiEnergy_le_quartic U
  have hn : 0≤bianchiEnergy U := sum_nonneg (fun _ _ =>sum_nonneg (fun _ _=>sq_nonneg _))
  constructor <;> linarith only [h.1,h.2,he,hb,hn]

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
