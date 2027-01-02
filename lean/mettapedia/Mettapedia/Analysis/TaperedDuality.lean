import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability of a quadratic comparison on a restricted region

Suppose a contractive dual test recovers a quadratic value on complete
data. Removing variables can both change the test and require a discount
on the energy of the observed variables. We control the resulting loss
by three weighted row and column estimates. The two small quantities are
the part of the unperturbed test on discounted coordinates and the defect
in the test identity. Their costs have different orders.

All spaces of coefficients may vary. The estimates use the real scalar
components, so a coordinate can include an internal index.
-/

set_option autoImplicit false
noncomputable section
namespace Mettapedia.Analysis.TaperedDuality

open Finset Matrix
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def cost (u x : ι → ℝ) : ℝ := ∑ i, (u i * x i)^2

lemma cost_nonneg (u x : ι → ℝ) : 0 ≤ cost u x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Two-sided sum test with a majorant. A zero output weight deletes a row. -/
def Schur (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (C : ℝ) : Prop :=
  ∃ M : Matrix ι κ ℝ, (∀ i j, 0 ≤ M i j) ∧
    (∀ i j, |u i * A i j| ≤ M i j * |v j|) ∧
    (∀ i, ∑ j, M i j ≤ C) ∧ (∀ j, ∑ i, M i j ≤ C)

variable {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {C D : ℝ}

theorem Schur.bound (h : Schur A u v C) (hC : 0 ≤ C) (x : κ → ℝ) :
    cost u (A *ᵥ x) ≤ C^2 * cost v x := by
  obtain ⟨M,hM,he,hr,hc⟩ := h
  have ha (i : ι) : (u i * (A *ᵥ x) i)^2 ≤
      C * ∑ j, M i j * (v j * x j)^2 := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    simp only [← mul_assoc (u i)]
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => hM i j)
      (fun j _ => mul_nonneg (hM i j) (sq_nonneg (v j * x j))) ?_) ?_
    · intro j _
      have hh := mul_le_mul_of_nonneg_right (he i j) (abs_nonneg (x j))
      rw [← abs_mul, mul_assoc (M i j), ← abs_mul] at hh
      have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rwa [sq_abs, mul_pow (M i j), sq_abs, sq (M i j), mul_assoc (M i j)] at ht
    · exact mul_le_mul_of_nonneg_right (hr i)
        (sum_nonneg fun j _ => mul_nonneg (hM i j) (sq_nonneg _))
  refine (sum_le_sum (s := univ) (fun i _ => ha i)).trans ?_
  rw [← Finset.mul_sum, sum_comm, sq C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  unfold cost
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

/-- Any input observations bounded by the radial profile, including
the noise rows, can earn a simultaneous quadratic allowance from the
output margin and the squared residual. -/
theorem Schur.allowance (h : Schur A u v C) (hc : 1 ≤ C)
    (hu : ∀ i, |u i| ≤ 1) (x : ι → ℝ) (y : κ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 64 * C^2 * t ≤ 1) :
    t * cost u x ≤ cost v y / 32 + ((x - A *ᵥ y) ⬝ᵥ (x - A *ᵥ y)) / 32 := by
  let z := A *ᵥ y
  have he : cost u x ≤ 2 * ((x-z) ⬝ᵥ (x-z)) + 2 * cost u z := by
    unfold cost dotProduct
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_right
      (show (u i)^2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2)
      (sq_nonneg (x i - z i))
    simp only [Pi.sub_apply]
    linarith only [hi, sq_nonneg (u i * (x i - z i) - u i * z i)]
  have ht'' : 64*t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ C^2 by nlinarith) ht
    linarith only [this, ht']
  have hn : 0 ≤ ((x-z) ⬝ᵥ (x-z)) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hb : cost u z ≤ C^2 * cost v y := h.bound (zero_le_one.trans hc) y
  change t * cost u x ≤ cost v y / 32 + ((x-z) ⬝ᵥ (x-z)) / 32
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_le_mul_of_nonneg_left hb ht,
    mul_le_mul_of_nonneg_right ht'' hn, mul_le_mul_of_nonneg_right ht' (cost_nonneg v y)]

private lemma one_row (x a b m : ℝ) (hm : |m| ≤ 1) :
    (x - a)^2 - (m*x)^2/2 - 2*x*b ≥
      (x-a)^2/8 - 3*(m*a)^2/2 - 8*b^2 - 2*a*b := by
  have hh : m^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2
  have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg (x-a))
  have h2 := sq_nonneg (m*(x-a)-2*(m*a))
  have h3 := sq_nonneg (x-a-8*b)
  linarith only [h1,h2,h3]

/-- The perturbed test recovers the actual output, but only the original
test has a contraction bound. No assumption on the sign of the defect. -/
theorem comparison (x a b m : ι → ℝ) (hm : ∀ i, |m i| ≤ 1) {Y : ℝ}
    (ht : x ⬝ᵥ (a + b) = Y) (ha : a ⬝ᵥ a ≤ Y) :
    Y + ((x-a) ⬝ᵥ (x-a))/8 ≤
      x ⬝ᵥ x - cost m x / 2 + 3*cost m a / 2 + 8*(b ⬝ᵥ b) + 2*(a ⬝ᵥ b) := by
  have hh := sum_le_sum (s := univ) (fun i _ => one_row (x i) (a i) (b i) (m i) (hm i))
  have hr : (x-a) ⬝ᵥ (x-a) = ∑ i, (x i - a i)^2 := by simp [dotProduct, sq]
  have hid : (x-a) ⬝ᵥ (x-a) = x ⬝ᵥ x - 2*(x ⬝ᵥ a) + a ⬝ᵥ a := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm a x]
    ring
  have hh' : (x-a) ⬝ᵥ (x-a)/8 - 3*cost m a / 2 - 8*(b ⬝ᵥ b) - 2*(a ⬝ᵥ b) ≤
      (x-a) ⬝ᵥ (x-a) - cost m x / 2 - 2 * (x ⬝ᵥ b) := by
    rw [hr]
    simp only [dotProduct, cost, div_eq_mul_inv, sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul, sq, mul_assoc] at hh ⊢
    exact hh
  rw [dotProduct_add] at ht
  linarith only [ht, ha, hid, hh']

private lemma cross (a b : ι → ℝ) (hu : ∀ i, 0 < u i)
    {r t : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : cost u a ≤ C^2 * t) (hb : cost u⁻¹ b ≤ r^2 * t) :
    a ⬝ᵥ b ≤ C*r*t := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => u i * a i) (fun i => u⁻¹ i * b i)
  have he : (∑ i, u i * a i * (u⁻¹ i * b i)) = a ⬝ᵥ b := by
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.inv_apply, mul_mul_mul_comm, mul_inv_cancel₀ (hu i).ne', one_mul]
  rw [he] at h
  have hh : (a ⬝ᵥ b)^2 ≤ (C*r*t)^2 := by
    refine h.trans ((mul_le_mul ha hb (cost_nonneg _ _) (by positivity)).trans_eq ?_)
    ring
  exact le_of_sq_le_sq hh (by positivity)

lemma undo_weight (b : ι → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) :
    b ⬝ᵥ b ≤ cost u⁻¹ b := by
  refine sum_le_sum fun i _ => ?_
  have hi := one_le_inv₀ (hu i) |>.mpr (hu' i)
  rw [Pi.inv_apply, mul_pow, ← sq]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hi)

/-- Discounted energy leaves both a square residual and a boundary term.
The coefficient of the latter is positive whenever the three indicated
costs add to less than one half. The discount on the input need only
be small on the reference test. -/
theorem stability (x : ι → ℝ) (y : κ → ℝ) (m : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hm : ∀ i, |m i| ≤ 1)
    {ε Y : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (ha : Schur A u v C) (hs : Schur A m v D) (hb : Schur B u⁻¹ v ε)
    (ht : x ⬝ᵥ ((A+B) *ᵥ y) = Y)
    (hn : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ Y) :
    Y - cost v y / 2 + (1/2 - (3*D^2/2 + 8*ε^2 + 2*C*ε)) * cost v y +
      ((x - A *ᵥ y) ⬝ᵥ (x - A *ᵥ y))/8 ≤ x ⬝ᵥ x - cost m x / 2 := by
  rw [add_mulVec] at ht
  have hh := comparison x (A *ᵥ y) (B *ᵥ y) m hm ht hn
  have hb' := hb.bound he y
  have hp := cross _ _ hu hc he (cost_nonneg v y) (ha.bound hc y) hb'
  have hl := (undo_weight _ hu hu').trans hb'
  linarith only [hh, hp, hl, hs.bound hd y]

/-- A sufficient common threshold for the two small Schur bounds. -/
lemma margin {δ : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ δ) (h : 32*C*δ ≤ 1) :
    1/4 ≤ (1/2 - (3*δ^2/2 + 8*δ^2 + 2*C*δ)) := by
  have h' : δ ≤ 1/32 := by linarith only [h, mul_le_mul_of_nonneg_right hc hd]
  linarith only [h, pow_le_pow_left₀ hd h' 2]

/-- The extension of the observed input adds U x and that of the output
adds V x. The correction contains the difference of the two adjoints,
before taking absolute values. -/
def correction (M : Matrix ι ν ℝ) (L : Matrix ν κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix ν ι ℝ) :=
  (Uᵀ * M - Vᵀ) * L

theorem recover (M : Matrix ι ν ℝ) (L : Matrix ν κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix ν ι ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (h : Mᵀ *ᵥ (x + U *ᵥ x) = L *ᵥ y + V *ᵥ x) :
    x ⬝ᵥ ((M*L + correction M L U V) *ᵥ y) = (L *ᵥ y) ⬝ᵥ (L *ᵥ y) := by
  have e := congrArg (fun z => (L *ᵥ y) ⬝ᵥ z) h
  simp only [correction, add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_transpose_mulVec]
  simp only [dotProduct_transpose_mulVec, add_dotProduct, dotProduct_add] at e
  rw [dotProduct_comm (U *ᵥ x)] at e
  linarith only [e]

/-- Exterior energy comparison for a completed tuple. The defect identity
is only required at the given data. The reference column L can have more
rows than physical coordinates. -/
theorem exterior (M : Matrix ι ν ℝ) (L : Matrix ν κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix ν ι ℝ) (x : ι → ℝ) (y : κ → ℝ) (m : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hm : ∀ i, |m i| ≤ 1)
    (hc : 1 ≤ C) (hd : 0 ≤ D) (hw : 32*C*D ≤ 1)
    (ha : Schur (M*L) u v C) (hs : Schur (M*L) m v D)
    (hb : Schur (correction M L U V) u⁻¹ v D)
    (ht : Mᵀ *ᵥ (x + U *ᵥ x) = L *ᵥ y + V *ᵥ x)
    (hn : ∀ z, (M *ᵥ z) ⬝ᵥ (M *ᵥ z) ≤ z ⬝ᵥ z) :
    (L *ᵥ y) ⬝ᵥ (L *ᵥ y) - cost v y / 2 + cost v y / 4 +
      ((x - (M*L) *ᵥ y) ⬝ᵥ (x - (M*L) *ᵥ y))/8 ≤ x ⬝ᵥ x - cost m x / 2 := by
  have hh := stability x y m hu hu' hm (zero_le_one.trans hc) hd hd ha hs hb
    (recover M L U V x y ht) (by rw [← mulVec_mulVec]; apply hn)
  linarith only [hh, mul_le_mul_of_nonneg_right (margin hc hd hw) (cost_nonneg v y)]

open Real

/-- Exponential rate may encode propagation between different scales. -/
def Localized (A : Matrix ι κ ℝ) (q : ι → κ → ℝ) (C : ℝ) : Prop :=
  (∀ i, ∑ j, |A i j| * exp (q i j) ≤ C) ∧ (∀ j, ∑ i, |A i j| * exp (q i j) ≤ C)

theorem Localized.schur {q : ι → κ → ℝ} {a : ℝ} (h : Localized A q C)
    (huw : ∀ i j, |u i| ≤ exp a * exp (q i j) * |v j|) :
    Schur A u v (C * exp a) := by
  refine ⟨Matrix.of fun i j => |A i j| * exp (q i j) * exp a, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [of_apply]
    positivity
  · intro i j
    rw [of_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right (huw i j) (abs_nonneg _)).trans_eq (by ring)
  · intro i
    simp only [of_apply, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.1 i) (exp_pos _).le
  · intro j
    simp only [of_apply, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2 j) (exp_pos _).le

/-- Half of the squared profile is the local energy discount. -/
def profile (α R : ℝ) (d : ι → ℝ) (i : ι) := exp (-α * max (d i - R) 0)

def discount (α R : ℝ) (d : ι → ℝ) (S : Set ι) : ι → ℝ :=
  S.indicator (profile α R d)

variable {α R : ℝ} {d : ι → ℝ} {r : κ → ℝ} {z : ι → κ → ℝ} {S : Set ι}

omit [Fintype ι] in
lemma profile_pos (α R : ℝ) (d : ι → ℝ) (i : ι) : 0 < profile α R d i :=
  exp_pos _

omit [Fintype ι] in
lemma profile_le_one (ha : 0 ≤ α) (R : ℝ) (d : ι → ℝ) (i : ι) :
    profile α R d i ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_right _ _))

omit [Fintype ι] in
lemma discount_bound (ha : 0 ≤ α) (R : ℝ) (d : ι → ℝ) (S : Set ι) (i : ι) :
    |discount α R d S i| ≤ 1 := by
  by_cases hi : i ∈ S
  · rw [discount, Set.indicator_of_mem hi, abs_of_pos (profile_pos _ _ _ _)]
    exact profile_le_one ha R d i
  · simp [discount, hi]

lemma Localized.ordinary (h : Localized A (fun i j => 2 * α * z i j) C)
    (ha : 0 ≤ α) (hz : ∀ i j, 0 ≤ z i j) (hd : ∀ i j, r j ≤ d i + z i j) (R : ℝ) :
    Schur A (profile α R d) (profile α R r) C := by
  have he (i : ι) (j : κ) : max (r j - R) 0 ≤ max (d i - R) 0 + 2 * z i j :=
    max_le (by linarith only [hd i j, hz i j, le_max_left (d i - R) (0:ℝ)])
      (by linarith only [hz i j, le_max_right (d i - R) (0:ℝ)])
  suffices hh : Schur A (profile α R d) (profile α R r) (C * exp 0) by simpa using hh
  refine h.schur fun i j => ?_
  rw [abs_of_pos (profile_pos _ _ _ _), abs_of_pos (profile_pos _ _ _ _), profile, profile,
    exp_zero, one_mul, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (he i j) ha]

/-- The measured rows move by at least a factor two in radius. The
one unit of slack allows a change of endpoint for the face label. -/
lemma Localized.separated (h : Localized A (fun i j => 2 * α * z i j) C)
    (ha : 0 ≤ α) (hr : ∀ j, R-1 ≤ r j)
    (hs : ∀ i ∈ S, ∀ j, 2 * r j ≤ d i + 2 * z i j) :
    Schur A (discount α R d S) (profile α R r) (C * exp (-α*(R-2))) := by
  refine h.schur fun i j => ?_
  by_cases hi : i ∈ S
  · have h1 : max (r j - R) 0 + (R-2) ≤ max (d i - R) 0 + 2 * z i j := by
      rw [← max_add_add_right]
      exact max_le (by linarith only [hr j, hs i hi j, le_max_left (d i - R) (0:ℝ)])
        (by linarith only [hr j, hs i hi j, le_max_left (d i - R) (0:ℝ)])
    rw [discount, Set.indicator_of_mem hi, abs_of_pos (profile_pos _ _ _ _),
      abs_of_pos (profile_pos _ _ _ _), profile, profile, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h1 ha]
  · rw [discount, Set.indicator_of_notMem hi, abs_zero]
    positivity

lemma Localized.boundary (h : Localized B (fun i j => α * (d i + r j + R)) C)
    (ha : 0 ≤ α) (hd : ∀ i, 0 ≤ d i) (hr : ∀ j, 0 ≤ r j) (hR : 0 ≤ R) :
    Schur B (profile α R d)⁻¹ (profile α R r) (C * exp (-α*(R-2))) := by
  refine h.schur fun i j => ?_
  have h1 := max_le (sub_le_self (d i) hR) (hd i)
  have h2 := max_le (sub_le_self (r j) hR) (hr j)
  rw [Pi.inv_apply, abs_of_pos (inv_pos.mpr (profile_pos _ _ _ _)),
    abs_of_pos (profile_pos _ _ _ _), profile, profile, ← exp_neg, ← exp_add,
    ← exp_add, exp_le_exp]
  linarith only [ha, mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 ha]

/-- The radius depends only on the two localization constants. The output
index j runs over observed direct coordinates outside the removed cube.
The reference test includes the final noise coordinates even if they do not
move farther from the center. Only the rows in S must be separated. -/
theorem exterior_of_localized (M : Matrix ι ν ℝ) (L : Matrix ν κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix ν ι ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hR : 2 ≤ R) (hr : ∀ j, R-1 ≤ r j)
    (hz : ∀ i j, 0 ≤ z i j) (hz' : ∀ i j, r j ≤ d i + z i j)
    (hs : ∀ i ∈ S, ∀ j, 2 * r j ≤ d i + 2 * z i j)
    (hc : 1 ≤ C) (ha : 0 < α) (hw : 2 + log (32*C^2)/α ≤ R)
    (ht : Mᵀ *ᵥ (x + U *ᵥ x) = L *ᵥ y + V *ᵥ x)
    (hn : ∀ t, (M *ᵥ t) ⬝ᵥ (M *ᵥ t) ≤ t ⬝ᵥ t)
    (h : Localized (M*L) (fun i j => 2 * α * z i j) C)
    (hb : Localized (correction M L U V) (fun i j => α * (d i + r j + R)) C) :
    (L *ᵥ y) ⬝ᵥ (L *ᵥ y)/2 - cost (profile α R r) y/4 +
      cost (profile α R r) y/8 + ((x - (M*L) *ᵥ y) ⬝ᵥ (x - (M*L) *ᵥ y))/16 ≤
        x ⬝ᵥ x/2 - cost (discount α R d S) x/4 := by
  have hc' : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have h1 : 32*C*(C*exp (-α*(R-2))) ≤ 1 := by
    have h2 := (div_le_iff₀ ha).mp (show log (32*C^2)/α ≤ R-2 by linarith only [hw])
    have h3 := exp_le_exp.mpr h2
    rw [exp_log (by positivity : 0 < 32*C^2)] at h3
    rw [neg_mul, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    rwa [mul_comm α, mul_assoc (32 : ℝ), ← sq]
  have h4 := hb.boundary ha.le hd (fun j => by linarith only [hR, hr j]) (by linarith)
  have he := exterior M L U V x y (discount α R d S)
    (profile_pos _ _ _) (profile_le_one ha.le _ _) (discount_bound ha.le _ _ _)
    hc (by positivity) h1 (h.ordinary ha.le hz hz' R) (h.separated ha.le hr hs) h4 ht hn
  linarith only [he]

variable {q t : ι → κ → ℝ}

theorem Localized.mono (h : Localized A q C) (ht : ∀ i j, t i j ≤ q i j)
    (hc : C ≤ D) : Localized A t D := by
  have he (i j) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (ht i j)) (abs_nonneg (A i j))
  exact ⟨fun i => (sum_le_sum fun j _ => he i j).trans ((h.1 i).trans hc),
    fun j => (sum_le_sum fun i _ => he i j).trans ((h.2 j).trans hc)⟩

theorem Localized.sub (h : Localized A q C) (k : Localized B q D) :
    Localized (A-B) q (C+D) := by
  have he (i j) : |(A-B) i j| * exp (q i j) ≤
      |A i j| * exp (q i j) + |B i j| * exp (q i j) := by
    rw [Matrix.sub_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (exp_pos _).le
  constructor
  · intro i
    refine (sum_le_sum fun j _ => he i j).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (h.1 i) (k.1 i)
  · intro j
    refine (sum_le_sum fun i _ => he i j).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (h.2 j) (k.2 j)

/-- It suffices to add length bounds on paths with nonzero coefficient.
One factor may already carry a negative exponent for a long detour. -/
theorem Localized.mul {p : κ → ν → ℝ} {w : ι → ν → ℝ} {G : Matrix κ ν ℝ}
    (h : Localized A q C) (k : Localized G p D) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : ∀ i j l, A i j ≠ 0 → G j l ≠ 0 → w i l ≤ q i j + p j l) :
    Localized (A * G) w (C*D) := by
  let a := fun i j => |A i j| * exp (q i j)
  let g := fun j l => |G j l| * exp (p j l)
  have he (i l) : |(A * G) i l| * exp (w i l) ≤ ∑ j, a i j * g j l := by
    rw [Matrix.mul_apply]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    dsimp [a,g]
    by_cases h1 : A i j = 0
    · simp [h1]
    by_cases h2 : G j l = 0
    · simp [h2]
    rw [abs_mul, mul_mul_mul_comm |A i j| (exp (q i j)), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hw i j l h1 h2)) (by positivity)
  constructor
  · intro i
    refine (sum_le_sum fun l _ => he i l).trans ?_
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.1 i) hd)
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (k.1 j) (by unfold a; positivity)
  · intro l
    refine (sum_le_sum fun i _ => he i l).trans ?_
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.2 l) hc)
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2 j) (by unfold g; positivity)

/-- The extension is confined to the inner two radii up to a detour s.
A direct row at that distance maps strictly inside the output hole.
Thus an extension meeting the exterior test requires a long detour
in at least one of the two kernels. -/
lemma detour {d e r s z R : ℝ} (hR : 4 ≤ R) (hr : R-1 ≤ r)
    (hs : 0 ≤ s)
    (hd : d ≤ 3*R + 2*s) (he : e ≤ 2*R + 2*s) (hm : 8*r ≤ e + 8*z) :
    d + r + 2*R ≤ 16*(s+z) := by
  linarith only [hR, hr, hs, hd, he, hm]

/-- Localization for the full correction follows from the lengths of its
two constituent paths. The term from the input extension U may grow
polynomially with the radius because its exponent contains -α R. -/
theorem correction_localized {M : Matrix ι ν ℝ} {L : Matrix ν κ ℝ}
    {U : Matrix ι ι ℝ} {V : Matrix ν ι ℝ} {s : ι → ι → ℝ} {e : ν → ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ α) (hR : 4 ≤ R) (hr : ∀ j, R-1 ≤ r j)
    (hs : ∀ i l, 0 ≤ s i l)
    (hd : ∀ i l, U l i ≠ 0 → d i ≤ 3*R + 2*s i l)
    (he : ∀ i l, U l i ≠ 0 → d l ≤ 2*R + 2*s i l)
    (hm : ∀ i l, U l i ≠ 0 → ∀ j, 8*r j ≤ d l + 8*z l j)
    (hu : Localized Uᵀ (fun i l => α * (16*s i l - R)) C)
    (ht : Localized (M*L) (fun l j => 16 * α * z l j) C)
    (hv : Localized Vᵀ (fun i k => α * (d i + e k + R)) C)
    (hl : Localized L (fun k j => α * |r j - e k|) C) :
    Localized (correction M L U V) (fun i j => α * (d i + r j + R)) (2*C^2) := by
  rw [correction, Matrix.sub_mul, Matrix.mul_assoc, show 2*C^2 = C*C+C*C by ring]
  refine Localized.sub (hu.mul ht hc hc ?_) (hv.mul hl hc hc ?_)
  · intro i l j hil _
    have ht' := detour hR (hr j) (hs i l) (hd i l hil) (he i l hil) (hm i l hil j)
    linarith only [mul_le_mul_of_nonneg_left ht' ha]
  · intro i k j _ _
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (r j - e k)) ha]

/-- Exterior estimate at scale ratio at least eight, from four individual
localization bounds. Rows changed by the incoming extension must have the
full scale separation. The other rows allow arbitrary lower scale ratios. -/
theorem exterior_of_detours {M : Matrix ι ν ℝ} {L : Matrix ν κ ℝ}
    {U : Matrix ι ι ℝ} {V : Matrix ν ι ℝ} {s : ι → ι → ℝ} {e : ν → ℝ}
    (x : ι → ℝ) (y : κ → ℝ) (hc : 1 ≤ C) (ha : 0 < α)
    (hR : 4 ≤ R) (hw : 2 + log (128*C^4)/α ≤ R)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ j, R-1 ≤ r j)
    (hz : ∀ i j, 0 ≤ z i j) (hz' : ∀ i j, r j ≤ d i + z i j)
    (hS : ∀ i ∈ S, ∀ j, 2 * r j ≤ d i + 2 * z i j)
    (hs : ∀ i l, 0 ≤ s i l)
    (hi : ∀ i l, U l i ≠ 0 → d i ≤ 3*R + 2*s i l)
    (he : ∀ i l, U l i ≠ 0 → d l ≤ 2*R + 2*s i l)
    (hm : ∀ i l, U l i ≠ 0 → ∀ j, 8*r j ≤ d l + 8*z l j)
    (hu : Localized Uᵀ (fun i l => α * (16*s i l - R)) C)
    (ht : Localized (M*L) (fun l j => 16 * α * z l j) C)
    (hv : Localized Vᵀ (fun i k => α * (d i + e k + R)) C)
    (hl : Localized L (fun k j => α * |r j - e k|) C)
    (htest : Mᵀ *ᵥ (x + U *ᵥ x) = L *ᵥ y + V *ᵥ x)
    (hn : ∀ t, (M *ᵥ t) ⬝ᵥ (M *ᵥ t) ≤ t ⬝ᵥ t) :
    (L *ᵥ y) ⬝ᵥ (L *ᵥ y)/2 - cost (profile α R r) y/4 +
      cost (profile α R r) y/8 + ((x - (M*L) *ᵥ y) ⬝ᵥ (x - (M*L) *ᵥ y))/16 ≤
        x ⬝ᵥ x/2 - cost (discount α R d S) x/4 := by
  have hb := correction_localized (zero_le_one.trans hc) ha.le hR hr hs hi he hm hu ht hv hl
  have h1 : C ≤ 2*C^2 := by nlinarith
  have h2 : 32 * (2*C^2)^2 = 128*C^4 := by ring
  exact exterior_of_localized M L U V x y hd (by linarith only [hR]) hr hz hz' hS
    (hc.trans h1) ha (by rw [h2]; exact hw) htest hn
    (ht.mono (fun i j => by linarith only [mul_nonneg ha.le (hz i j)]) h1) hb

end Mettapedia.Analysis.TaperedDuality
