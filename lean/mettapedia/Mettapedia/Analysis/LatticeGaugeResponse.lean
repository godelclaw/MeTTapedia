import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A finite-range calibration of the linear gauge identity

For four unit phases, `response` is a Hermitian Laurent matrix annihilating
both the forward-gradient symbol and constant fields. It obeys the reality
condition `T(z⁻¹) = star(T(z))`. Its stencil has integer displacements of
L1 length at most three and exponentially weighted coefficient rows at most
`2 * exp(3 * eta)`, for every nonnegative eta before phases or torus size.

Nevertheless no volume-independent Maxwell-relative bound holds. At the
valid torus phase `theta = 2*pi/(n+3)` and polarization `(0,1,I,0)`, its
quadratic form is `2*sin(theta)`, whereas the Maxwell form is
`4*(1-cos(theta))`. The obstruction survives every positive scalar multiple.

This is an independent, indefinite Abelian Fourier calibration, embedded
in four components. The Laurent expansion and torus-phase inequality are proved
here; no real-space Fourier dictionary or generated SU(2) density is
identified. In particular this is not a Yang--Mills susceptibility
counterexample. It rules out deriving a curvature-relative error estimate
from linear gauge cancellation and small local rows alone. Controlled local
gauge-invariant interaction data or another proved cancellation can impose
stronger restrictions.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate Matrix BigOperators Topology
namespace Mettapedia.Analysis.LatticeGaugeResponse

/-- Unit phases of the four forward shifts. -/
abbrev Phases := Fin 4 → Circle

def delta (z : Phases) (i : Fin 4) : ℂ := (z i:ℂ)-1
def average (z : Phases) (i : Fin 4) : ℂ := (1+star (z i:ℂ))/2
def central (z : Phases) (i : Fin 4) : ℂ := ((z i:ℂ)-star (z i:ℂ))/2

def curlMatrix (z : Phases) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,-central z 2,central z 1,0;
     central z 2,0,-central z 0,0;
     -central z 1,central z 0,0,0;
     0,0,0,0]

/-- `B* C B`, with central curl `C` on the first three components. -/
def response (z : Phases) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>star (average z i)*curlMatrix z i j*average z j

lemma average_delta (z : Phases) (i : Fin 4) :
    average z i*delta z i=central z i := by
  have h : star (z i:ℂ)*(z i:ℂ)=1 := by
    simpa [Complex.star_def,Complex.normSq_eq_norm_sq,mul_comm] using Complex.mul_conj (z i:ℂ)
  unfold average delta central
  linear_combination (1/2:ℂ)*h

lemma star_central (z : Phases) (i : Fin 4) : star (central z i) = -central z i := by
  simp only [central,star_div₀,star_sub,star_star,star_ofNat]
  ring

theorem response_isHermitian (z : Phases) : (response z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [response,curlMatrix,Matrix.conjTranspose_apply,star_mul,star_central] <;> ring

lemma curlMatrix_central (z : Phases) : (curlMatrix z).mulVec (central z)=0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,curlMatrix,Matrix.vecHead,Matrix.vecTail] <;> ring

/-- Exact linear gauge cancellation for every unit phase, including zero modes. -/
theorem response_gradient (z : Phases) : (response z).mulVec (delta z)=0 := by
  funext i
  change (∑j,star (average z i)*curlMatrix z i j*average z j*delta z j)=0
  simp_rw [mul_assoc,average_delta]
  rw [←mul_sum]
  have h := congrFun (curlMatrix_central z) i
  exact (congrArg (fun w : ℂ=>star (average z i)*w) h).trans (mul_zero _)

lemma norm_average_le (z : Phases) (i : Fin 4) : ‖average z i‖ ≤ 1 := by
  unfold average
  rw [norm_div,Complex.norm_ofNat]
  have h := norm_add_le (1:ℂ) (star (z i:ℂ))
  simp only [norm_one,norm_star,Circle.norm_coe] at h
  norm_num at *
  linarith only [h]

lemma norm_central_le (z : Phases) (i : Fin 4) : ‖central z i‖ ≤ 1 := by
  unfold central
  rw [norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (z i:ℂ) (star (z i:ℂ))
  simp only [norm_star,Circle.norm_coe] at h
  norm_num at *
  linarith only [h]

theorem response_row_le (z : Phases) (i : Fin 4) : (∑j,‖response z i j‖) ≤ 2 := by
  have h (i j k : Fin 4) : ‖average z i‖*‖central z k‖*‖average z j‖ ≤ 1 := by
    have h0 : ‖average z i‖*‖central z k‖ ≤ 1 := by
      have ht := mul_le_mul_of_nonneg_left (norm_central_le z k) (norm_nonneg (average z i))
      simpa using ht.trans (by simpa using norm_average_le z i)
    exact (mul_le_mul_of_nonneg_right h0 (norm_nonneg (average z j))).trans
      (by simpa using norm_average_le z j)
  fin_cases i <;> simp [response,curlMatrix,Fin.sum_univ_succ,norm_neg]
  all_goals nlinarith only [h 0 1 2,h 0 2 1,h 1 0 2,h 1 2 0,h 2 0 1,h 2 1 0]


lemma response_one : response (1 : Phases)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [response,curlMatrix,central]

/-- Reality of the Laurent response. -/
theorem response_inverse (z : Phases) (i j : Fin 4) :
    response (z⁻¹) i j=star (response z i j) := by
  have hz (k : Fin 4) : ((z⁻¹) k:ℂ)=star (z k:ℂ) := Circle.coe_inv_eq_conj (z k)
  fin_cases i <;> fin_cases j <;>
    simp only [response,curlMatrix,average,central,hz]
  all_goals simp [star_mul,star_div₀,star_add,star_sub] <;> ring

abbrev Displacement := Fin 4 → ℤ

def basis (i : Fin 4) : Displacement := fun j=>if j=i then 1 else 0

def monomial (z : Phases) (r : Displacement) : Circle := ∏i,z i^r i

lemma monomial_zero (z : Phases) : monomial z 0=1 := by simp [monomial]

lemma monomial_add (z : Phases) (r t : Displacement) :
    monomial z (r+t)=monomial z r*monomial z t := by
  simp only [monomial,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

lemma monomial_neg (z : Phases) (r : Displacement) :
    monomial z (-r)=(monomial z r)⁻¹ := by
  simp only [monomial,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

lemma monomial_basis (z : Phases) (i : Fin 4) : monomial z (basis i)=z i := by
  simp [monomial,basis]

lemma basis_length (i : Fin 4) : (∑j,|basis i j|)=1 := by
  simp only [basis,apply_ite abs,abs_one,abs_zero]
  simp

/-- Three elementary shifts in each Laurent monomial. -/
def stencilOffset (i j k : Fin 4) (a b c : Fin 2) : Displacement :=
  (if a=0 then 0 else basis i)+(if b=0 then basis k else -basis k)-
    (if c=0 then 0 else basis j)

def stencilCoefficient (b : Fin 2) : ℝ := if b=0 then 1/8 else -1/8

def stencilTerm (z : Phases) (i j k : Fin 4) (a b c : Fin 2) : ℂ :=
  (stencilCoefficient b:ℂ)*(monomial z (stencilOffset i j k a b c):ℂ)

lemma stencilOffset_length (i j k : Fin 4) (a b c : Fin 2) :
    (∑r,|stencilOffset i j k a b c r|) ≤ 3 := by
  have hb (i : Fin 4) : (∑r,|basis i r|)=1 := basis_length i
  have he (u v w : Displacement) : (∑r,|u r+v r-w r|) ≤
      (∑r,|u r|)+(∑r,|v r|)+(∑r,|w r|) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun r _=>(abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  have h := he (if a=0 then 0 else basis i) (if b=0 then basis k else -basis k)
    (if c=0 then 0 else basis j)
  change (∑r,|stencilOffset i j k a b c r|) ≤ _ at h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simpa [basis_length] using h.trans (by simp [hb])

lemma stencilTerm_formula (z : Phases) (i j k : Fin 4) (a b c : Fin 2) :
    stencilTerm z i j k a b c=
      (stencilCoefficient b:ℂ)*(if a=0 then 1 else (z i:ℂ))*
        (if b=0 then (z k:ℂ) else star (z k:ℂ))*
        (if c=0 then 1 else star (z j:ℂ)) := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0
  all_goals
    simp only [stencilTerm,stencilOffset,ha,hb,hc,ite_true,ite_false,
      sub_eq_add_neg,monomial_add,monomial_neg,monomial_basis,monomial_zero,
      Circle.coe_mul,Circle.coe_one,Circle.coe_inv_eq_conj,←Complex.star_def,
      inv_one]
    ring

lemma stencil_expansion (z : Phases) (i j k : Fin 4) :
    star (average z i)*central z k*average z j=
      ∑a : Fin 2,∑b : Fin 2,∑c : Fin 2,stencilTerm z i j k a b c := by
  simp [stencilTerm_formula,Fin.sum_univ_two,stencilCoefficient,average,central,
    star_div₀,star_add]
  ring

lemma norm_stencilTerm (z : Phases) (i j k : Fin 4) (a b c : Fin 2) :
    ‖stencilTerm z i j k a b c‖=(1/8:ℝ) := by
  rw [stencilTerm,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real]
  fin_cases b <;> norm_num [stencilCoefficient]

lemma stencil_weighted_budget {η : ℝ} (hη : 0 ≤ η) (i j k : Fin 4) :
    (∑a : Fin 2,∑b : Fin 2,∑c : Fin 2,
      Real.exp (η*(∑r,|stencilOffset i j k a b c r| : ℤ))*
        |stencilCoefficient b|) ≤ Real.exp (3*η) := by
  calc
    _  ≤ ∑_a : Fin 2,∑_b : Fin 2,∑_c : Fin 2,Real.exp (3*η)*(1/8:ℝ) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      have hc : |stencilCoefficient b|=(1/8:ℝ) := by fin_cases b <;> norm_num [stencilCoefficient]
      rw [hc]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hl : (∑r,|stencilOffset i j k a b c r| : ℤ) ≤ 3 := stencilOffset_length i j k a b c
      have hlR : ((∑r,|stencilOffset i j k a b c r| : ℤ):ℝ) ≤ 3 := by exact_mod_cast hl
      nlinarith only [mul_le_mul_of_nonneg_left hlR hη]
    _ =_ := by simp;ring

def orientation : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-1,1,0;1,0,-1,0;-1,1,0,0;0,0,0,0]

def curlIndex : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  !![0,2,1,0;2,0,0,0;1,0,0,0;0,0,0,0]

/-- Exact finite Laurent representation of every response entry. -/
lemma response_stencil (z : Phases) (i j : Fin 4) :
    response z i j=∑a : Fin 2,∑b : Fin 2,∑c : Fin 2,
      (orientation i j:ℂ)*stencilTerm z i j (curlIndex i j) a b c := by
  simp only [←mul_sum,←stencil_expansion]
  fin_cases i <;> fin_cases j <;>
    simp [response,curlMatrix,orientation,curlIndex]

/-- Coefficient budget before coalescing equal periodic displacements. -/
def weightedStencilRow (η : ℝ) (i : Fin 4) : ℝ :=
  ∑j,|orientation i j| *(∑a : Fin 2,∑b : Fin 2,∑c : Fin 2,
    Real.exp (η*(∑r,|stencilOffset i j (curlIndex i j) a b c r| : ℤ))*
      |stencilCoefficient b|)

/-- Weighted coefficient budget, before the torus size or phases are chosen. -/
theorem weightedStencilRow_le {η : ℝ} (hη : 0 ≤ η) (i : Fin 4) :
    weightedStencilRow η i ≤ 2*Real.exp (3*η) := by
  calc
    _  ≤ ∑j : Fin 4,|orientation i j| *Real.exp (3*η) := sum_le_sum (fun j _=>
      mul_le_mul_of_nonneg_left (stencil_weighted_budget hη i j (curlIndex i j)) (abs_nonneg _))
    _  ≤ _ := by
      fin_cases i <;> simp [orientation,Fin.sum_univ_succ]
      all_goals nlinarith only [Real.exp_pos (3*η)]

def axial (θ : ℝ) : Phases := ![Circle.exp θ,1,1,1]
def helical : Fin 4 → ℂ := ![0,1,Complex.I,0]

def quadratic (z : Phases) (v : Fin 4 → ℂ) : ℝ :=
  (∑i,star (v i)*((response z).mulVec v) i).re

/-- The forward lattice Maxwell symbol, with each unordered pair counted once. -/
def maxwell (z : Phases) (v : Fin 4 → ℂ) : ℝ :=
  (∑i : Fin 4,∑j : Fin 4,if i<j then ‖delta z i*v j-delta z j*v i‖^2 else 0)

lemma central_axial (θ : ℝ) : central (axial θ) 0=Complex.I*(Real.sin θ:ℂ) := by
  simp [central,axial,Circle.coe_exp,Complex.exp_mul_I]
  apply Complex.ext <;> simp

lemma quadratic_helical (θ : ℝ) : quadratic (axial θ) helical=2*Real.sin θ := by
  have h0 := central_axial θ
  dsimp only [axial] at h0
  simp [quadratic,response,curlMatrix,helical,Matrix.mulVec,Fin.sum_univ_succ,
    Matrix.vecHead,Matrix.vecTail,average,axial,h0,Complex.sin_ofReal_re]
  ring

lemma maxwell_helical (θ : ℝ) : maxwell (axial θ) helical=2*‖(Circle.exp θ:ℂ)-1‖^2 := by
  simp [maxwell,helical,delta,axial,Fin.sum_univ_succ]
  ring

lemma phase_chord_sq (θ : ℝ) : ‖(Circle.exp θ:ℂ)-1‖^2=2*(1-Real.cos θ) := by
  rw [←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Circle.coe_exp]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

def torusAngle (n : ℕ) : ℝ := 2*Real.pi/(n+3:ℝ)

/-- The axial phase is a genuine root for side `n+3`. -/
lemma axial_torus_period (n : ℕ) : (axial (torusAngle n) 0)^(n+3)=1 := by
  simp only [axial,Matrix.cons_val_zero]
  rw [←Circle.exp_natCast_mul]
  have he : (n+3:ℝ)*torusAngle n=2*Real.pi := by
    unfold torusAngle
    field_simp
  convert Circle.exp_two_pi using 1
  exact congrArg Circle.exp (by simpa using he)

lemma axial_torus_period_all (n : ℕ) (i : Fin 4) :
    (axial (torusAngle n) i)^(n+3)=1 := by
  fin_cases i
  · exact axial_torus_period n
  all_goals simp [axial]

lemma torusAngle_pos (n : ℕ) : 0<torusAngle n := by unfold torusAngle;positivity

lemma torusAngle_le_half_pi (n : ℕ) (hn : (4:ℝ) ≤ n+3) : torusAngle n ≤ Real.pi/2 := by
  unfold torusAngle
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n+3)).mpr
  have h := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
  nlinarith only [h]

lemma maxwell_helical_le (θ : ℝ) : maxwell (axial θ) helical ≤ 2*θ^2 := by
  rw [maxwell_helical,phase_chord_sq]
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- A bounded local gauge-annihilating response need not be Maxwell-relative. -/
theorem no_uniform_maxwell_relative_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ n : ℕ,K*maxwell (axial (torusAngle n)) helical<quadratic (axial (torusAngle n)) helical := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (Real.pi^2*K))
  have hn1 : (1:ℝ)<n := (le_max_left _ _).trans_lt hn
  have hnK : Real.pi^2*K<n := (le_max_right _ _).trans_lt hn
  have hN : (0:ℝ)<n+3 := by positivity
  have hN4 : (4:ℝ) ≤ n+3 := by linarith only [hn1]
  have hθ := torusAngle_pos n
  have hθmax := torusAngle_le_half_pi n hN4
  have hs := Real.mul_le_sin hθ.le hθmax
  have hsmall : K*torusAngle n<2/Real.pi := by
    apply (lt_div_iff₀ Real.pi_pos).mpr
    rw [show K*torusAngle n*Real.pi=2*(Real.pi^2*K)/(n+3) by unfold torusAngle;ring]
    apply (div_lt_iff₀ hN).mpr
    linarith only [hnK]
  have hstrict := mul_lt_mul_of_pos_right hsmall (by positivity : 0<2*torusAngle n)
  refine ⟨n, ?_⟩
  calc
    K*maxwell (axial (torusAngle n)) helical  ≤ K*(2*torusAngle n^2) := mul_le_mul_of_nonneg_left (maxwell_helical_le _) hK
    _ <(4/Real.pi)*torusAngle n := by
      calc
        _ =K*torusAngle n*(2*torusAngle n) := by ring
        _ <(2/Real.pi)*(2*torusAngle n) := hstrict
        _ =_ := by ring
    _  ≤ quadratic (axial (torusAngle n)) helical := by
      rw [quadratic_helical]
      calc
        _ =2*((2/Real.pi)*torusAngle n) := by ring
        _  ≤ 2*Real.sin (torusAngle n) := mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Arbitrarily small scalar errors still fail a uniform Maxwell comparison. -/
theorem no_uniform_small_maxwell_relative_bound (ε K : ℝ) (hε : 0<ε) (hK : 0 ≤ K) :
    ∃n : ℕ,K*maxwell (axial (torusAngle n)) helical<
      ε*quadratic (axial (torusAngle n)) helical := by
  obtain ⟨n,hn⟩ := no_uniform_maxwell_relative_bound (K/ε) (div_nonneg hK hε.le)
  refine ⟨n, ?_⟩
  have h := mul_lt_mul_of_pos_left hn hε
  calc
    _ =ε*((K/ε)*maxwell (axial (torusAngle n)) helical) := by field_simp
    _ <_ := h

end Mettapedia.Analysis.LatticeGaugeResponse
