import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparing quadratic forms by varying a diagonal weight

If every diagonal compression of a second form satisfies the upper
bound for the corresponding compression of a nonnegative symmetric
kernel up to a uniform additive error, positive tests of the two
forms can be compared directly. A strictly positive test determines
both the weight and a supersolution for the Schur test.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace Mettapedia.Analysis.DiagonalKernelComparison

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]

def row (μ : Measure X) (A : X × X → ℝ) (u : X → ℝ) (x : X) :=
  ∫ y, A (x,y) * u y ∂μ

def form (μ : Measure X) (A : X × X → ℝ) (u : X → ℝ) :=
  ∫ x, u x * row μ A u x ∂μ

def mass (μ : Measure X) (u : X → ℝ) := ∫ x, u x^2 ∂μ

variable {A : X × X → ℝ} {u : X → ℝ}

@[local fun_prop] private lemma crow (h : Continuous A) (hu : Continuous u) :
    Continuous (row μ A u) := by
  let F : X → X → ℝ := fun x y => A (x,y)*u y
  have hc : Continuous F.uncurry := by
    change Continuous (fun p : X × X => A p * u p.2)
    fun_prop
  unfold row
  simpa only [Measure.restrict_univ, F] using
    (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ)

private lemma ci {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X] in
private lemma swap (h : Continuous A) (hs : ∀ x y, A (x,y) = A (y,x))
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * row μ A g x ∂μ) = ∫ x, g x * row μ A f x ∂μ := by
  simp only [row, ← integral_const_mul]
  rw [integral_integral_swap (ci (by fun_prop))]
  exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [hs y x]
    ring))

private lemma two_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    2 * x * y ≤ (x^2/a) * b + a * (y^2/b) := by
  field_simp
  nlinarith only [sq_nonneg (x*b-y*a)]

/-- A positive supersolution for the row integral bounds all real tests. -/
theorem schur (h : Continuous A) (hs : ∀ x y, A (x,y) = A (y,x))
    (ha : ∀ p, 0 ≤ A p) (hu : Continuous u) (hp : ∀ x, 0 < u x)
    {t : ℝ} (hb : ∀ x, row μ A u x ≤ t * u x)
    {f : X → ℝ} (hf : Continuous f) :
    form μ A f ≤ t * mass μ f := by
  let g (x : X) := f x^2/u x
  have hg : Continuous g := (hf.pow 2).div hu (fun x => (hp x).ne')
  have step (x : X) : 2 * (f x * row μ A f x) ≤
      g x * row μ A u x + u x * row μ A g x := by
    simp only [row, ← integral_const_mul]
    rw [← integral_add (ci (by fun_prop)) (ci (by fun_prop))]
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro y
    dsimp only [g]
    linarith only [mul_le_mul_of_nonneg_left (two_prod (hp x) (hp y) (f x) (f y)) (ha (x,y))]
  have hh := integral_mono (μ := μ) (ci (by fun_prop)) (ci (by fun_prop)) step
  rw [integral_const_mul, integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    swap h hs hu hg] at hh
  have tail : (∫ x, g x * row μ A u x ∂μ) ≤ t * mass μ f := by
    rw [mass, ← integral_const_mul]
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro x
    have := hp x
    exact (mul_le_mul_of_nonneg_left (hb x)
      (div_nonneg (sq_nonneg (f x)) this.le)).trans_eq (by field_simp)
  unfold form
  linarith only [hh, tail]

def weighted (z : X → ℝ) (A : X × X → ℝ) (p : X × X) :=
  z p.1 * (A p * z p.2)

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsFiniteMeasure μ] in
lemma weighted_row (μ : Measure X) (A : X × X → ℝ) (u z : X → ℝ) (x : X) :
    row μ (weighted z A) u x = z x * row μ A (z*u) x := by
  simp only [row, weighted, Pi.mul_apply, ← integral_const_mul, mul_assoc]

/-- Every compression that bounds the reference form by t also
bounds the competing form by t + δ. Only the reference kernel needs
continuity. The second form can come from a measurable kernel. -/
def Comparison (μ : Measure X) (A : X × X → ℝ) (D : (X → ℝ) → ℝ) (δ : ℝ) : Prop :=
  ∀ z : X → ℝ, Continuous z → (∀ x, 0 ≤ z x) → (∀ x, z x ≤ 1) →
  ∀ t : ℝ, 0 < t →
  (∀ f : X → ℝ, Continuous f → form μ (weighted z A) f ≤ t * mass μ f) →
  ∀ f : X → ℝ, Continuous f → D (z*f) ≤ (t+δ) * mass μ f

/-- The diagonal multiplier is chosen after the positive test. -/
theorem compare (h : Continuous A) (hs : ∀ x y, A (x,y) = A (y,x))
    (ha : ∀ p, 0 ≤ A p) {D : (X → ℝ) → ℝ} {δ : ℝ} (hd : Comparison μ A D δ)
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) {t : ℝ} (ht : 0 < t) :
    D f ≤ (t+δ) * (mass μ f + form μ A f / t) := by
  let B (x : X) := row μ A f x + t*f x
  have hb (x : X) : t*f x ≤ B x :=
    le_add_of_nonneg_left (integral_nonneg fun y => mul_nonneg (ha (x,y)) (hp y).le)
  have pb (x : X) : 0 < B x := (mul_pos ht (hp x)).trans_le (hb x)
  have cb : Continuous B := (crow h hf).add (continuous_const.mul hf)
  let z (x : X) := Real.sqrt (t*f x / B x)
  have cz : Continuous z :=
    ((continuous_const.mul hf).div cb (fun x => (pb x).ne')).sqrt
  have pz (x : X) : 0 < z x := Real.sqrt_pos.mpr (div_pos (mul_pos ht (hp x)) (pb x))
  have uz (x : X) : z x ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one (pb x)).mpr (hb x))
  have ez (x : X) : z x ^ 2 * B x = t * f x := by
    unfold z
    rw [Real.sq_sqrt (div_pos (mul_pos ht (hp x)) (pb x)).le, div_mul_cancel₀ _ (pb x).ne']
  let v (x : X) := f x/z x
  have cv : Continuous v := hf.div cz (fun x => (pz x).ne')
  have pv (x : X) : 0 < v x := div_pos (hp x) (pz x)
  have zv : z*v = f := funext fun x => mul_div_cancel₀ _ (pz x).ne'
  have r (x : X) : row μ (weighted z A) v x ≤ t * v x := by
    rw [weighted_row, zv]
    apply le_of_mul_le_mul_right _ (pz x)
    unfold v
    rw [mul_assoc t, div_mul_cancel₀ _ (pz x).ne', ← ez x]
    have h₀ : row μ A f x ≤ B x := le_add_of_nonneg_right (mul_pos ht (hp x)).le
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (z x))]
  have bound (q : X → ℝ) (hq : Continuous q) := schur (μ := μ) (A := weighted z A)
    (by unfold weighted; fun_prop)
    (fun x y => by dsimp [weighted]; rw [hs x y]; ring)
    (fun p => mul_nonneg (pz _).le (mul_nonneg (ha _) (pz _).le)) cv pv r hq
  have out := hd z cz (fun x => (pz x).le) uz t ht bound v cv
  have mv (x : X) : v x ^ 2 = f x ^ 2 + f x * row μ A f x / t := by
    have e := ez x
    unfold B at e
    unfold v
    have hz := pz x
    field_simp
    linarith only [congrArg (fun y => f x * y) e, e]
  rw [zv, mass] at out
  simp_rw [mv] at out
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)), integral_div] at out
  exact out

/-- For a unit test and a reference contraction the choice t = √δ
gives an additive error of 2√δ + δ. -/
theorem error (h : Continuous A) (hs : ∀ x y, A (x,y) = A (y,x))
    (ha : ∀ p, 0 ≤ A p) {D : (X → ℝ) → ℝ} {δ : ℝ} (hd : Comparison μ A D δ)
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) (hunit : mass μ f = 1)
    (hc : form μ A f ≤ 1) (hδ : 0 < δ) :
    D f - form μ A f ≤ 2 * Real.sqrt δ + δ := by
  have ht := Real.sqrt_pos.mpr hδ
  have hb := compare h hs ha hd hf hp ht
  rw [hunit] at hb
  have he : (Real.sqrt δ + δ) * (1 + form μ A f / Real.sqrt δ) =
      (1 + Real.sqrt δ) * (Real.sqrt δ + form μ A f) := by
    conv_lhs => arg 1; arg 2; rw [← Real.sq_sqrt hδ.le]
    field_simp
  rw [he] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left hc ht.le, Real.sq_sqrt hδ.le]

end Mettapedia.Analysis.DiagonalKernelComparison
