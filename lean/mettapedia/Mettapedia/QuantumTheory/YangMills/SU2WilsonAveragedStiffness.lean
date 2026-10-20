import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackgroundSoft
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSchur
import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

/-!
# Depth-uniform stiffness of actual averaged Wilson Schur forms

At compatible constant Cartan backgrounds, exact stationary lifts construct
histories in the actual free coordinates. Every intermediate mismatch is
retained and only the finest lattice has a bare Maxwell action. The actual
Schur-generated link precision bounds the coarse phased Maxwell form with
coefficient alpha/(alpha+32), before volume, depth and holonomy.

The next conditional precision consequently has the positive uniform rate
alpha / ((alpha+32) * (65536+32/alpha) * pi^2), and its exact inverse form is
bounded by the reciprocal rate. This rate is independent of elimination
depth, unlike the earlier bound on the complete joint history coordinates.

These are quadratic fluctuation estimates. They do not order background
determinants, bound nonlinear relative finite-temperature errors, or prove
spatial decay for the generated conditional law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical ComplexOrder Matrix
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBackground
open MaxwellAveragedBackgroundSoft
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedGaussian SU2WilsonAveragedSchur
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

def generatedPrecision (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    (j : ℕ) → Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ →
      Matrix (Link 4 n) (Link 4 n) ℂ
  | 0,A=>eliminatedPrecision n α (fun μ=>(u 1 μ)^2) A
  | j+1,A=>generatedPrecision n α u j
      (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)

def historyCost (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ)
    (h : MaxwellAveragedBackgroundSoft.History n (j+1)) : ℝ:=
  quadratic A (finest n (j+1) h)+α*penalty (fun k μ=>(u k μ)^2) n (j+1) h

def stationaryRoot (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) (v : Link 4 n → ℂ) :
    RootIndex n → ℂ:=
  minimizer (conditionalPrecision n α ζ A) (rootBlockMatrix n ζ) α v

lemma extendMatrix_mulVec (n : ℕ) (a : RootIndex n → ℂ) :
    extendMatrix n *ᵥ a=extendL n a:=LinearMap.toMatrix'_mulVec _ _

theorem stationaryRoot_cost (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hH : (conditionalPrecision n α ζ A).PosDef) (v : Link 4 n → ℂ) :
    quadratic A (extendL n (stationaryRoot n α ζ A v))+
      α*mass (v-block ζ (extendL n (stationaryRoot n α ζ A v)))=
      quadratic (eliminatedPrecision n α ζ A) v := by
  have h:=minimizer_cost ((extendMatrix n).conjTranspose*A*extendMatrix n)
    (rootBlockMatrix n ζ) α hH v
  rw [restricted_quadratic,extendMatrix_mulVec] at h
  simpa only [stationaryRoot,conditionalPrecision,eliminatedPrecision,mass,
    rootBlockMatrix_mulVec,blockL_apply,Pi.sub_apply] using h

/-- Exact stationary histories for the actual changing-volume Schur recursion. -/
theorem exists_stationary_history (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j α u A).PosDef → ∀v : Link 4 n → ℂ,
      ∃h : MaxwellAveragedBackgroundSoft.History n (j+1),
        coarse n (j+1) h=v ∧ historyCost n j α u A h=quadratic (generatedPrecision n α u j A) v := by
  intro j
  induction j with
  | zero=>
    intro A hH v
    rw [historyPrecision_zero] at hH
    refine ⟨(extendL n (stationaryRoot n α (fun μ=>(u 1 μ)^2) A v),v),rfl,?_⟩
    simpa only [historyCost,finest,penalty,mismatch,zero_add,generatedPrecision] using
      stationaryRoot_cost n α (fun μ=>(u 1 μ)^2) A hH v
  | succ j ih=>
    intro A hH v
    let K:=eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
    obtain ⟨h,hv,hc⟩:=ih K (historyPrecision_eliminated_posDef n j α u A hH) v
    let w:=extendL (scaleIndex n (j+1))
      (stationaryRoot (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A (finest n (j+1) h))
    refine ⟨(w,h),hv,?_⟩
    have he:=stationaryRoot_cost (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
      (conditionalPrecision_posDef n j α u A hH) (finest n (j+1) h)
    change quadratic A w+α*(penalty (fun k μ=>(u k μ)^2) n (j+1) h+
      mass (finest n (j+1) h-block (fun μ=>(u (j+2) μ)^2) w))=_
    change quadratic K (finest n (j+1) h)+α*penalty (fun k μ=>(u k μ)^2) n (j+1) h=_ at hc
    change quadratic A w+α*mass (finest n (j+1) h-block (fun μ=>(u (j+2) μ)^2) w)=
      quadratic K (finest n (j+1) h) at he
    change _=quadratic (generatedPrecision n α u j K) v
    linarith

lemma maxwellPrecision_quadratic (n : ℕ) (ζ : Fin 4 → ℂ) (v : Link 4 n → ℂ) :
    quadratic (maxwellPrecision n ζ) v=energy ζ v := by
  unfold quadratic maxwellPrecision
  rw [Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_quadratic,Complex.ofReal_re]
  rw [show curlMatrix n ζ *ᵥ v=curlL ζ v from LinearMap.toMatrix'_mulVec _ _]
  rfl

/-- Exact all-depth generated Maxwell stiffness, uniform also in flat holonomy. -/
theorem generatedPrecision_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (v : Link 4 n → ℂ) :
    MaxwellAveragedSoft.softRate α*energy (fun μ=>(b 0 μ:ℂ)^2) v≤
      quadratic (generatedPrecision n α (fun k μ=>(b k μ:ℂ)) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2))) v := by
  have hg:=gramMatrix_posDef hα n j b hb
  rw [gramMatrix_eq_historyPrecision hα.le] at hg
  obtain ⟨h,hv,hc⟩:=exists_stationary_history n α (fun k μ=>(b k μ:ℂ)) j _ hg v
  have hz : ∀k μ,‖(b k μ:ℂ)^2‖=1:=by intro k μ;rw [norm_pow,(b k μ).norm_coe];norm_num
  have hscale : ∀k μ,(b k μ:ℂ)^2=((b (k+1) μ:ℂ)^2)^2:=by
    intro k μ
    have h : (b (k+1) μ:ℂ)^2=(b k μ:ℂ):=by
      simpa only [Circle.coe_pow] using congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)
    rw [h]
  have he:=uniform_history_coercivity hα (fun k μ=>(b k μ:ℂ)^2) hz hscale n (j+1) h
  rw [hv] at he
  rw [←hc]
  simpa only [historyCost,maxwellPrecision_quadratic] using he

lemma conditionalPrecision_quadratic (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) (a : RootIndex n → ℂ) :
    quadratic (conditionalPrecision n α ζ A) a=
      quadratic A (extendL n a)+α*mass (block ζ (extendL n a)) := by
  unfold quadratic conditionalPrecision
  rw [Matrix.add_mulVec,dotProduct_add,Complex.add_re,Matrix.smul_mulVec,dotProduct_smul]
  rw [Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_quadratic]
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,rootBlockMatrix_mulVec,blockL_apply]
  rw [show (star a ⬝ᵥ (((extendMatrix n).conjTranspose*A*extendMatrix n) *ᵥ a)).re=
    quadratic A (extendL n a) from by
      simpa only [quadratic,extendMatrix_mulVec] using restricted_quadratic (extendMatrix n) A a]
  rfl

lemma softRate_le_one {α : ℝ} (hα : 0<α) : MaxwellAveragedSoft.softRate α≤1 := by
  unfold MaxwellAveragedSoft.softRate
  exact (div_le_one (by positivity)).mpr (by linarith)

def uniformConditionalRate (α : ℝ) : ℝ:=
  4*MaxwellAveragedSoft.softRate α*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2

lemma uniformConditionalRate_pos {α : ℝ} (hα : 0<α) : 0<uniformConditionalRate α := by
  unfold uniformConditionalRate
  exact div_pos (mul_pos (mul_pos (by norm_num) (MaxwellAveragedSoft.softRate_pos hα))
    (SU2WilsonAveragedFixedRoot.fixedNoiseRate_pos hα 0)) (sq_pos_of_pos Real.pi_pos)

lemma uniformConditionalRate_eq {α : ℝ} (hα : 0<α) :
    uniformConditionalRate α=α/((α+32)*(65536+32/α)*Real.pi^2) := by
  have hc : 0<65536+32/α:=by positivity
  have ha : 0<α+32:=by positivity
  simp only [uniformConditionalRate,MaxwellAveragedSoft.softRate,
    SU2WilsonAveragedFixedRoot.fixedNoiseRate,SU2WilsonAveragedFixedRoot.fixedNoiseFactor,
    SU2WilsonAveragedEntropy.curvatureAmplification,pow_zero,mul_one]
  field_simp [ne_of_gt hα,ne_of_gt hc,ne_of_gt ha,Real.pi_ne_zero]
  ring

/-- A spatially untruncated conditional form retains the same coercivity
after every finite number of finer Schur eliminations. The rate is chosen
before volume, depth and compatible constant Cartan holonomies. -/
theorem generated_conditional_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : RootIndex n → ℂ) :
    uniformConditionalRate α*(∑i,‖a i‖^2)≤
      quadratic (conditionalPrecision n α (fun μ=>(b 1 μ:ℂ)^2)
        (generatedPrecision (doubleIndex n) α (fun k μ=>(b (k+1) μ:ℂ)) j
          (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun μ=>(b (j+2) μ:ℂ)^2)))) a := by
  have ht : ∀k μ,(b (k+1+1) μ)^2=b (k+1) μ:=fun k μ=>hb (k+1) μ
  have hA:=generatedPrecision_lower hα (doubleIndex n) j (fun k μ=>b (k+1) μ) ht (extendL n a)
  have hbase:=chargedTangentAction_lower hα n 0 b hb a
  rw [chargedTangentAction_eq_gram hα.le n 0 _ (fun k μ=>(b k μ).norm_coe),
    gramMatrix_eq_historyPrecision hα.le,historyPrecision_zero] at hbase
  change (2*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2)*(∑i,‖a i‖^2)≤
    (1/2:ℝ)*quadratic (conditionalPrecision n α (fun μ=>(b 1 μ:ℂ)^2)
      (maxwellPrecision (doubleIndex n) (fun μ=>(b 1 μ:ℂ)^2))) a at hbase
  rw [conditionalPrecision_quadratic,maxwellPrecision_quadratic] at hbase
  rw [conditionalPrecision_quadratic]
  have hc:=softRate_le_one hα
  have hc0:=(MaxwellAveragedSoft.softRate_pos hα).le
  have hm:=mass_nonneg (block (fun μ=>(b 1 μ:ℂ)^2) (extendL n a))
  have hscaled:=mul_le_mul_of_nonneg_left hbase hc0
  have hp:=mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hα.le hm)
  change MaxwellAveragedSoft.softRate α*energy (fun μ=>(b 1 μ:ℂ)^2) (extendL n a)≤
    quadratic (generatedPrecision (doubleIndex n) α (fun k μ=>(b (k+1) μ:ℂ)) j
      (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun μ=>(b (j+2) μ:ℂ)^2))) (extendL n a) at hA
  calc
    _ = 2*(MaxwellAveragedSoft.softRate α*
        (2*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2*(∑i,‖a i‖^2))) := by
      unfold uniformConditionalRate
      ring
    _ ≤ MaxwellAveragedSoft.softRate α*(energy (fun μ=>(b 1 μ:ℂ)^2) (extendL n a)+
        α*mass (block (fun μ=>(b 1 μ:ℂ)^2) (extendL n a))) := by linarith only [hscaled]
    _ ≤ _ := by nlinarith only [hA,hp]

lemma conditionalPrecision_isHermitian (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) (hA : A.IsHermitian) :
    (conditionalPrecision n α ζ A).IsHermitian := by
  simp only [Matrix.IsHermitian,conditionalPrecision,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,hA.eq,Matrix.mul_assoc]

lemma eliminatedPrecision_isHermitian (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) (hA : A.IsHermitian) :
    (eliminatedPrecision n α ζ A).IsHermitian := by
  have hH:=conditionalPrecision_isHermitian n α ζ A hA
  simp only [Matrix.IsHermitian,eliminatedPrecision,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,star_pow,Complex.star_def,Complex.conj_ofReal,
    hH.inv.eq,Matrix.mul_assoc]

lemma generatedPrecision_isHermitian (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      A.IsHermitian → (generatedPrecision n α u j A).IsHermitian := by
  intro j
  induction j with
  | zero=>intro A hA;exact eliminatedPrecision_isHermitian n α _ A hA
  | succ j ih=>intro A hA;exact ih _ (eliminatedPrecision_isHermitian _ α _ A hA)

def generatedConditional (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle) :
    Matrix (RootIndex n) (RootIndex n) ℂ:=
  conditionalPrecision n α (fun μ=>(b 1 μ:ℂ)^2)
    (generatedPrecision (doubleIndex n) α (fun k μ=>(b (k+1) μ:ℂ)) j
      (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun μ=>(b (j+2) μ:ℂ)^2)))

theorem generatedConditional_posDef {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    (generatedConditional n j α b).PosDef := by
  apply posDef_of_lower _ _ (uniformConditionalRate_pos hα)
    (fun a=>generated_conditional_lower hα n j b hb a)
  apply conditionalPrecision_isHermitian
  apply generatedPrecision_isHermitian
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- The inverse-form estimate for the actual generated conditional precision.
The same positive rate precedes every finite spatial volume and depth. -/
theorem generatedConditional_inverse_le {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (v : RootIndex n → ℂ) :
    quadratic (generatedConditional n j α b)⁻¹ v≤(∑i,‖v i‖^2)/uniformConditionalRate α :=
  inverse_quadratic_le _ (generatedConditional_posDef hα n j b hb) (uniformConditionalRate_pos hα)
    (fun a=>generated_conditional_lower hα n j b hb a) v

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness
