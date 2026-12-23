import Mettapedia.Analysis.ConstrainedPencil
import Mettapedia.QuantumTheory.YangMills.WilsonGridDrift
import Mathlib.Data.Matrix.Composition

/-!
# The constrained homogeneous kinetic symbol

We use the real pencil obtained by substituting `it` for the background
amplitude in the homogeneous Fourier symbol. The fourth coefficient is
unchanged by this rotation. All products keep their colour order. The
constraint row and column are evaluated at the moving background.
-/

set_option autoImplicit false
noncomputable section

open Matrix Finset Mettapedia.ProbabilityTheory.Spherical
open Mettapedia.Analysis.LogDetVariation

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift

abbrev Ray := Direction (Fin 4)

lemma ray_sum (p : Ray) : ∑ i, (coord i p)^2 = 1 := by
  have hn := mem_sphere_zero_iff_norm.mp p.property
  have he := congrArg (· ^ 2) hn
  rw [EuclideanSpace.norm_sq_eq] at he
  simpa [Real.norm_eq_abs] using he

variable {ι : Type*} [Fintype ι]

def velocity (A : Background ι) (p : Ray) := ∑ i, coord i p • A i

def mass (A : Background ι) := ∑ i, A i * A i

lemma pure_mass (A : Background ι) : trace (mass A * mass A) = planar A := by
  simp only [mass, Finset.sum_mul_sum, trace_sum, planar, orderFour,
    ← Matrix.mul_assoc]

lemma mixed_mass (A : Background ι) (p : Ray) :
    trace (velocity A p * velocity A p * mass A) =
      quadratic (fun i j => ∑ k, orderFour A i j k k) p := by
  rw [Matrix.mul_assoc]
  simp only [velocity, mass, Finset.sum_mul]
  simp only [Finset.mul_sum, trace_sum]
  simp only [quadratic,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, orderFour,
    ← Matrix.mul_assoc, Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma pure_velocity (A : Background ι) (p : Ray) :
    trace (velocity A p * velocity A p * velocity A p * velocity A p) =
      quartic (orderFour A) p := by
  simp only [Matrix.mul_assoc]
  simp only [velocity, Finset.sum_mul]
  simp only [Finset.mul_sum, trace_sum, quartic,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, orderFour, ← Matrix.mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

lemma scalar_coefficient (A : Background ι) (p : Ray) :
    traceQuartic ((2:ℝ) • velocity A p) (mass A) = scalar A p := by
  simp only [traceQuartic, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    pure_mass, mixed_mass, pure_velocity, scalar, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply]
  ring

def column (A : Background ι) : Matrix (Fin 4 × ι) ι ℝ :=
  of fun r j => A r.1 r.2 j

def row (A : Background ι) : Matrix ι (Fin 4 × ι) ℝ :=
  of fun i c => A c.1 i c.2

lemma row_column (A B : Background ι) : row A * column B = ∑ i, A i * B i := by
  ext i j
  simp [row, column, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

variable [DecidableEq ι]

def rays (p : Ray) : Background ι := fun i => coord i p • (1 : Mat ι)

def wave (A : Background ι) (p : Ray) (t : ℝ) : Background ι := rays p + t • A

lemma wave_gram (A : Background ι) (p : Ray) (t : ℝ) :
    ∑ i, wave A p t i * wave A p t i = pencil ((2:ℝ) • velocity A p) (mass A) t := by
  have he (i) : wave A p t i * wave A p t i =
      (coord i p)^2 • (1 : Mat ι) + t • (2 : ℝ) • coord i p • A i + t^2 • (A i * A i) := by
    simp only [wave, Pi.add_apply, Pi.smul_apply, rays, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one]
    module
  simp only [he, sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, ray_sum, one_smul,
    pencil, velocity, mass]

abbrev Blocks (ι : Type*) := Matrix (Fin 4) (Fin 4) (ColorOp ι)

def combine := compAlgEquiv (Fin 4) ι ℝ ℝ

def repeatBlock (X : ColorOp ι) := combine (diagonal (fun _ => X))

def magnetic (A : Background ι) := combine (of fun i k => bracket (A i) (A k))

lemma trace_blocks (T : Blocks ι) : trace (combine T) = ∑ i, trace (T i i) := by
  simp [combine, Matrix.trace, Fintype.sum_prod_type]

lemma repeat_mul (X Y : ColorOp ι) :
    repeatBlock X * repeatBlock Y = repeatBlock (X * Y) := by
  rw [repeatBlock, repeatBlock, repeatBlock, ← map_mul, diagonal_mul_diagonal]

lemma trace_repeat (X : ColorOp ι) : trace (repeatBlock X) = 4 * trace X := by
  rw [repeatBlock, trace_blocks]
  simp

lemma trace_cross (A : Background ι) (X : ColorOp ι) :
    trace (repeatBlock X * magnetic A) = 0 := by
  rw [repeatBlock, magnetic, ← map_mul, trace_blocks]
  simp [diagonal_mul, bracket]

lemma trace_magnetic (A : Background ι) : trace (magnetic A * magnetic A) = -spin A := by
  have he (i j : Fin 4) : bracket (A j) (A i) = -bracket (A i) (A j) := by
    rw [bracket, bracket, neg_sub]
  rw [magnetic, ← map_mul, trace_blocks, spin, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, trace_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [of_apply]
  rw [he i j, Matrix.mul_neg, trace_neg]

lemma kinetic_coefficient (A : Background ι) (X Y : ColorOp ι) :
    traceQuartic (repeatBlock X) (repeatBlock Y + (2 : ℝ) • magnetic A) =
      4 * traceQuartic X Y + 2 * spin A := by
  have he : trace (magnetic A * repeatBlock Y) = 0 := by
    rw [trace_mul_comm, trace_cross]
  simp only [traceQuartic, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
    trace_smul, smul_eq_mul, repeat_mul, trace_repeat, trace_cross, trace_magnetic, he]
  ring

lemma blocks_column (T : Blocks ι) (A : Background ι) :
    combine T * column A = column (fun i => ∑ j, T i j * A j) := by
  ext ⟨i,u⟩ v
  simp [combine, column, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma repeat_column (X : ColorOp ι) (A : Background ι) :
    repeatBlock X * column A = column (fun i => X * A i) := by
  rw [repeatBlock, blocks_column]
  simp [diagonal_apply, ite_mul]

lemma row_repeat (X : ColorOp ι) (A : Background ι) :
    row A * repeatBlock X = row (fun i => A i * X) := by
  ext i ⟨j,v⟩
  have he (k : Fin 4) (u : ι) :
      (if k = j then X else 0) u v = if k = j then X u v else 0 := by split <;> simp
  simp [combine, repeatBlock, row, Matrix.mul_apply, Fintype.sum_prod_type, diagonal_apply,
    he, mul_ite]

omit [DecidableEq ι] in
lemma column_mul (A : Background ι) (Y : ColorOp ι) :
    column A * Y = column (fun i => A i * Y) := by
  ext
  simp [column, Matrix.mul_apply]

lemma constraint_correction (A E : Background ι) (p : Ray) :
    correction (repeatBlock ((2:ℝ) • velocity A p)) ((2:ℝ) • velocity A p)
      (row (rays p)) (row A) (column E) = -longitudinal A E p := by
  have h₁ : trace (row (rays p) * column E * velocity A p) =
      quadratic (fun i j => trace (A j * E i)) p := by
    rw [row_column, velocity, Finset.sum_mul_sum, quadratic]
    simp only [trace_sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, rays, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      trace_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [trace_mul_comm]; ring
  have h₂ : trace (row (rays p) * repeatBlock ((2:ℝ) • velocity A p) * column E) =
      2 * quadratic (fun i j => trace (A j * E i)) p := by
    rw [row_repeat, row_column]
    simp only [rays, Matrix.smul_mul, one_mul, velocity, Finset.sum_mul, trace_sum,
      trace_smul, smul_eq_mul, quadratic, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [correction, Matrix.sub_mul, Matrix.mul_smul, trace_sub, trace_smul, trace_sub, h₁, h₂,
    row_column, trace_sum]
  simp only [longitudinal, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul]
  ring

def defect (A : Background ι) : Background ι :=
  fun i => ∑ j, bracket (A j) (bracket (A i) (A j))

lemma wave_bracket (A : Background ι) (p : Ray) (t : ℝ) (i j : Fin 4) :
    bracket (wave A p t i) (wave A p t j) = t^2 • bracket (A i) (A j) := by
  simp only [wave, Pi.add_apply, Pi.smul_apply, rays, bracket, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  module

lemma wave_defect (A : Background ι) (p : Ray) (t : ℝ) :
    defect (wave A p t) = t^3 • defect A := by
  funext i
  rw [defect, Pi.smul_apply, defect, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [wave_bracket]
  simp only [wave, Pi.add_apply, Pi.smul_apply, rays, bracket, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  module

lemma wave_operator (A : Background ι) (p : Ray) (t : ℝ) :
    repeatBlock (mass (wave A p t)) + (2:ℝ) • magnetic (wave A p t) =
      pencil (repeatBlock ((2:ℝ) • velocity A p))
        (repeatBlock (mass A) + (2:ℝ) • magnetic A) t := by
  have he : magnetic (wave A p t) = t^2 • magnetic A := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [magnetic, combine, wave_bracket]
  have hm : mass (wave A p t) = pencil ((2:ℝ) • velocity A p) (mass A) t :=
    wave_gram A p t
  rw [he, hm]
  have hr : repeatBlock (pencil ((2:ℝ) • velocity A p) (mass A) t) =
      pencil (repeatBlock ((2:ℝ) • velocity A p)) (repeatBlock (mass A)) t := by
    rw [repeatBlock, repeatBlock, repeatBlock, pencil, pencil, ← map_smul, ← map_smul,
      ← map_one combine, ← map_add, ← map_add]
    apply congrArg combine
    ext i j : 2
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [hr, pencil, pencil, smul_add, add_assoc, smul_comm (2:ℝ) (t^2)]

theorem intertwining (A : Background ι) :
    (repeatBlock (mass A) + (2:ℝ) • magnetic A) * column A =
      column A * mass A - column (defect A) := by
  rw [Matrix.add_mul, repeat_column, Matrix.smul_mul, magnetic, blocks_column, column_mul]
  have hc (i : Fin 4) :
      mass A * A i + (2:ℝ) • (∑ j, bracket (A i) (A j) * A j) =
        A i * mass A - defect A i := by
    have hh := longitudinal_column A i
    simp only [defect, bracket, mass, Matrix.neg_mul, Matrix.mul_neg,
      two_mul, Matrix.add_mul, Finset.sum_add_distrib, two_smul] at hh ⊢
    rw [← hh]
    abel
  ext ⟨i,u⟩ v
  simpa [column] using congrArg (fun X => X u v) (hc i)

def vacuum (A : Background ι) (p : Ray) :=
  constrained (repeatBlock ((2:ℝ) • velocity A p))
    (repeatBlock (mass A) + (2:ℝ) • magnetic A)
    ((2:ℝ) • velocity A p) (mass A)
    (row (rays p)) (row A) (fun t => column (wave A p t))

theorem vacuum_fourth (A : Background ι) (p : Ray) :
    HasFourth (vacuum A p) (integrand A (defect A) p) := by
  have hg (t : ℝ) : (row (rays p) + t • row A) * column (wave A p t) =
      pencil ((2:ℝ) • velocity A p) (mass A) t := by
    rw [show row (rays p) + t • row A = row (wave A p t) from rfl, row_column, wave_gram]
  have hw (t : ℝ) :
      pencil (repeatBlock ((2:ℝ) • velocity A p)) (repeatBlock (mass A) + (2:ℝ) • magnetic A) t *
        column (wave A p t) = column (wave A p t) * pencil ((2:ℝ) • velocity A p) (mass A) t -
        t^3 • column (defect A) := by
    rw [← wave_operator, intertwining, wave_defect, ← wave_gram]
    rfl
  have h := constrained_fourth _ _ _ _ _ _ (column (defect A))
    (fun t => column (wave A p t)) hg hw
  rw [kinetic_coefficient, scalar_coefficient, constraint_correction] at h
  unfold vacuum
  convert h using 1
  simp only [integrand, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
  ring

open Topology Filter MeasureTheory Mettapedia.Analysis.LatticeQuadrature

/-- Symmetric differences of the bordered log determinant itself. -/
def fourthSample (A : Background ι) (p : Ray) (t : ℝ) :=
  (vacuum A p (2*t) + vacuum A p (-(2*t)) -
    4 * (vacuum A p t + vacuum A p (-t))) / (24 * t^4)

lemma fourth_limit (A : Background ι) (p : Ray) :
    Tendsto (fourthSample A p) (𝓝[≠] 0) (𝓝 (integrand A (defect A) p)) :=
  (vacuum_fourth A p).extract

def density (A : Background ι) : Angular where
  toFun p := limUnder (𝓝[≠] 0) (fourthSample A p)
  continuous_toFun := by
    have he : (fun p => limUnder (𝓝[≠] 0) (fourthSample A p)) =
        ⇑(integrand A (defect A)) := funext fun p => (fourth_limit A p).limUnder_eq
    rw [he]
    exact (integrand A (defect A)).continuous

lemma density_eq (A : Background ι) : density A = integrand A (defect A) := by
  ext p
  exact (fourth_limit A p).limUnder_eq

/-- The angular integral vanishes on all commuting backgrounds. -/
theorem commuting_density (A : Background ι) (hc : ∀ i j, Commute (A i) (A j)) :
    mean (Fin 4) (density A) = 0 := by
  rw [density_eq, vanishes_of_commuting A _ hc]

def summed (x : Fin 4 → Vector3) (a : ℝ) (G : Space (Fin 4) → ℝ) (n : ℕ) :=
  meshSum n (cutoff (density (fun i => adj (x i))) a + G) / (2 * Real.pi) ^ 4

/-- Take the fourth coefficient at each nonzero direction before sending the
mesh spacing to zero at fixed integer dilation. -/
theorem kinetic_decrement (x : Fin 4 → Vector3) {a : ℝ} (ha : 0 < a)
    {G : Space (Fin 4) → ℝ} (hG : Admissible G) (hc : ∀ᵐ p, ContinuousAt G p)
    {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => summed x a G (b * n) - summed x a G n) atTop
      (𝓝 (-(11 / (3 * Real.pi ^ 2)) * action x * Real.log b)) := by
  simp only [summed, density_eq]
  exact grid_difference x _ ha hG hc hb

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift
