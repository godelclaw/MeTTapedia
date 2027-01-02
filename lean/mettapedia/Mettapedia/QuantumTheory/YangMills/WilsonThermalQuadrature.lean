import Mettapedia.QuantumTheory.YangMills.WilsonThermalPolynomial
import Mettapedia.QuantumTheory.YangMills.SU2HaarMonomials
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization

/-!
# Rational evaluation of a complete Wilson polynomial integral

Expand ordered quaternion products in commuting real coordinates.
Each coefficient retains its sign, and occurrences of the same link
are contracted together. The reference evaluator uses full expansion.
Its correctness does not depend on a particular ordering of faces.
-/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.ThermalPolynomial
open SU2WilsonBlockPilot (SU2)
open SU2HaarMonomials
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

namespace Expansion

abbrev Term (ι : Type) := ℚ × (ι → Word)
abbrev Poly (ι : Type) := List (Term ι)

variable {ι : Type}

def join (a b : Term ι) : Term ι :=
  (a.1 * b.1, fun i => a.2 i ++ b.2 i)

def mul (f g : Poly ι) := f.flatMap (fun a => g.map (join a))
def scalar (r : ℚ) : Poly ι := [(r,fun _ => [])]

def sub (f g : Poly ι) := f ++ mul (scalar (-1)) g

def power (f : Poly ι) : ℕ → Poly ι
  | 0 => scalar 1
  | n+1 => mul (power f n) f

def exponential (f : Poly ι) : ℕ → Poly ι
  | 0 => scalar 1
  | n+1 => exponential f n ++ mul (power f (n+1)) (scalar (1 / (n+1).factorial))

def variableAt [DecidableEq ι] (i : ι) (j : Fin 4) : Poly ι :=
  [(1,fun k => if k = i then [j] else [])]

variable [Fintype ι]

def value (f : Poly ι) : ℚ :=
  (f.map fun a => a.1 * ∏ i, moment (a.2 i)).sum

noncomputable def term (a : Term ι) (U : ι → SU2) : ℝ :=
  a.1 * ∏ i, monomial (a.2 i) (U i)

noncomputable def eval (f : Poly ι) (U : ι → SU2) : ℝ :=
  (f.map fun a => term a U).sum

@[fun_prop] theorem continuous_term (a : Term ι) : Continuous (term a) := by
  unfold term
  fun_prop

@[simp] theorem eval_cons (a : Term ι) (f : Poly ι) (U : ι → SU2) :
    eval (a::f) U = term a U + eval f U := rfl

@[simp] theorem eval_nil (U : ι → SU2) : eval [] U = 0 := rfl

@[fun_prop] theorem continuous_eval (f : Poly ι) : Continuous (eval f) := by
  induction f with
  | nil => exact continuous_const
  | cons a f ih => exact (continuous_term a).add ih

theorem integral_term (a : Term ι) :
    (∫ U, term a U) = ↑(a.1 * ∏ i, moment (a.2 i)) := by
  unfold term
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : ι => SU2)
    (fun i => monomial (a.2 i)), Rat.cast_mul, Rat.cast_prod]
  simp only [moment_eq]

theorem value_eq (f : Poly ι) : (value f : ℝ) = ∫ U, eval f U := by
  induction f with
  | nil => simp [value]
  | cons a f ih =>
    simp only [eval_cons, integral_add (integrable_continuous_fun volume (continuous_term a))
      (integrable_continuous_fun volume (continuous_eval f)), integral_term, ← ih]
    simp [value]

@[simp] theorem eval_append (f g : Poly ι) (U : ι → SU2) :
    eval (f ++ g) U = eval f U + eval g U := by
  simp [eval]

@[simp] theorem eval_scalar (r : ℚ) (U : ι → SU2) : eval (scalar r) U = r := by
  simp [scalar, term]

private lemma term_join (a b : Term ι) (U : ι → SU2) :
    term (join a b) U = term a U * term b U := by
  simp only [term, join, monomial, List.map_append, List.prod_append, prod_mul_distrib, Rat.cast_mul]
  ring

@[simp] theorem eval_mul (f g : Poly ι) (U : ι → SU2) :
    eval (mul f g) U = eval f U * eval g U := by
  have ha (a : Term ι) : eval (g.map (join a)) U = term a U * eval g U := by
    simp only [eval, List.map_map, Function.comp_def, term_join, List.sum_map_mul_left]
  induction f with
  | nil => simp [mul]
  | cons a f ih =>
    simp only [mul, List.flatMap_cons, eval_append, ha, eval_cons, add_mul] at ih ⊢
    rw [ih]

@[simp] theorem eval_sub (f g : Poly ι) (U : ι → SU2) :
    eval (sub f g) U = eval f U - eval g U := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_power (f : Poly ι) (k : ℕ) (U : ι → SU2) :
    eval (power f k) U = eval f U ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, eval_mul, ih, pow_succ]

theorem eval_exponential (f : Poly ι) (k : ℕ) (U : ι → SU2) :
    eval (exponential f k) U = truncation k (eval f U) := by
  induction k with
  | zero => simp [exponential, truncation]
  | succ k ih =>
    rw [exponential, eval_append, ih, truncation, truncation, sum_range_succ _ (k+1)]
    simp [div_eq_mul_inv]

@[simp] theorem eval_variableAt [DecidableEq ι] (i : ι) (j : Fin 4) (U : ι → SU2) :
    eval (variableAt i j) U = coord j (U i) := by
  simp only [variableAt, eval_cons, eval_nil, add_zero, term, Rat.cast_one, one_mul]
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · simp
  intro k _ h
  simp [h]

abbrev Vector (ι : Type) := Fin 4 → Poly ι

local infixl:70 " *ₚ " => mul
local infixl:65 " -ₚ " => sub
local infixl:65 " +ₚ " => List.append

def ordered (a b : Vector ι) : Vector ι :=
  ![a 0 *ₚ b 0 -ₚ a 1 *ₚ b 1 -ₚ a 2 *ₚ b 2 -ₚ a 3 *ₚ b 3,
    a 0 *ₚ b 1 +ₚ a 1 *ₚ b 0 +ₚ a 2 *ₚ b 3 -ₚ a 3 *ₚ b 2,
    a 0 *ₚ b 2 -ₚ a 1 *ₚ b 3 +ₚ a 2 *ₚ b 0 +ₚ a 3 *ₚ b 1,
    a 0 *ₚ b 3 +ₚ a 1 *ₚ b 2 -ₚ a 2 *ₚ b 1 +ₚ a 3 *ₚ b 0]

def conjugate (a : Vector ι) : Vector ι :=
  ![a 0, scalar (-1) *ₚ a 1, scalar (-1) *ₚ a 2, scalar (-1) *ₚ a 3]

def Represents (U : ι → SU2) (a : Vector ι) (V : SU2) : Prop :=
  ∀ i, eval (a i) U = coord i V

variable {U : ι → SU2} {a b : Vector ι} {V W : SU2}

theorem Represents.ordered_mul (ha : Represents U a V) (hb : Represents U b W) :
    Represents U (ordered a b) (V * W) := by
  intro i
  fin_cases i <;>
    simp [ordered, List.append_eq, ha _, hb _, coord, SU2WilsonCoordinates.quaternion_mul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, sub_eq_add_neg, add_assoc]

theorem Represents.conjugate_inv (ha : Represents U a V) :
    Represents U (conjugate a) V⁻¹ := by
  intro i
  simp only [coord, SU2WilsonAveragedLinearization.quaternion_inv_star]
  fin_cases i <;> simp [conjugate, ha _, coord]

theorem represents_link [DecidableEq ι] (i : ι) :
    Represents U (variableAt i) (U i) := fun j => eval_variableAt i j U

def product {I : Type} (f : I → Poly ι) : List I → Poly ι
  | [] => scalar 1
  | i::l => mul (f i) (product f l)

theorem eval_product {I : Type} (f : I → Poly ι) (l : List I) (U : ι → SU2) :
    eval (product f l) U = (l.map (fun i => eval (f i) U)).prod := by
  induction l with
  | nil => simp [product]
  | cons i l ih => simp [product, ih]

end Expansion

open CenteredConnectors (Axis)
open CenteredWords (Field)
open StrongCouplingCrossing (Plane)
open SU2WilsonBlockIntegration (potential)
open Expansion

variable {X Y : Type} [AddCommGroup X] [DecidableEq X] [Fintype X]

def loop (e : Axis → X) (x : X) (a b : Axis) : Expansion.Vector (X × Axis) :=
  ordered (ordered (ordered (variableAt (x,a)) (variableAt (x + e a,b)))
    (conjugate (variableAt (x + e b,a)))) (conjugate (variableAt (x,b)))

theorem represents_loop (e : Axis → X) (x : X) (a b : Axis) (U : Field X SU2) :
    Represents U (loop e x a b) (face e U x (a,false) (b,false)) :=
  (((represents_link (x,a)).ordered_mul (represents_link (x + e a,b))).ordered_mul
    (represents_link (x + e b,a)).conjugate_inv).ordered_mul
      (represents_link (x,b)).conjugate_inv

def factor (e : Axis → X) (β : ℚ) (k : ℕ) (i : Plane 4 × X) : Poly (X × Axis) :=
  exponential (mul (scalar β) (scalar 1 ++ loop e i.2 i.1.1.1 i.1.1.2 0)) k

theorem eval_factor (e : Axis → X) (β : ℚ) (k : ℕ) (i : Plane 4 × X) (U : Field X SU2) :
    eval (factor e β k i) U =
      truncation k (β * (2 - potential (face e U i.2 (i.1.1.1,false) (i.1.1.2,false)))) := by
  rw [factor, eval_exponential, eval_mul, eval_append, eval_scalar, eval_scalar,
    represents_loop e i.2 _ _ U 0, SU2WilsonBlockIntegration.Thermal.potential_eq,
    SU2WilsonCoordinates.scalar_eq_quaternion_re, Rat.cast_one]
  congr 2
  simp [coord]
  ring

/-- The order may be chosen to suit the geometry. -/
def enumerates (s : List (Plane 4 × X)) : Prop := s.Nodup ∧ s.toFinset = univ

/-- Rational arithmetic only. Each repeated link has a single word in each term. -/
def quadrature (e : Axis → X) (β : ℚ) (k : ℕ) (s : List (Plane 4 × X)) : ℚ :=
  value (product (factor e β k) s)

theorem quadrature_eq (e : Axis → X) (β : ℚ) (k : ℕ)
    {s : List (Plane 4 × X)} (hs : enumerates s) :
    (quadrature e β k s : ℝ) = partition e β k := by
  rw [quadrature, value_eq, partition]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  rw [eval_product, ← List.prod_toFinset _ hs.1, hs.2]
  exact prod_congr rfl fun i _ => eval_factor e β k i U

variable [AddCommGroup Y] [DecidableEq Y] [Fintype Y]

/-- A rational comparison at one resolution. The analytic input left
outside the quadrature is the comparison with the physical defect. -/
theorem pass_rational (e : Axis → X) (f : Axis → Y)
    (hV : Fintype.card Y = 16 * Fintype.card X)
    {s : List (Plane 4 × X)} {t : List (Plane 4 × Y)} (hs : enumerates s) (ht : enumerates t)
    {β : ℚ} {D ε : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k)
    (hpoly : (quadrature e β k s)^16 / quadrature f β k t < 201/200)
    (hsmall : ε + 96 * Fintype.card X * loss k ≤ 1/200)
    (hcut : D ≤ 16 * Real.log (∫ U, wilson e β U) -
      Real.log (∫ V, wilson f β V) + ε) :
    D < 1/100 := by
  refine pass e f hV (β := (β : ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hk)
    hk' ?_ hsmall hcut
  rw [← quadrature_eq e β k hs, ← quadrature_eq f β k ht]
  have hp : (↑((quadrature e β k s)^16 / quadrature f β k t) : ℝ) < ↑(201/200 : ℚ) :=
    Rat.cast_lt.mpr hpoly
  push_cast at hp
  exact hp

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.ThermalPolynomial
