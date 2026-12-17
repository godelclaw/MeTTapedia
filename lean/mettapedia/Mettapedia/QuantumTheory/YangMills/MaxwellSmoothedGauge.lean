import Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock

/-!
# A periodic representative from translated coordinate paths

Average the line integral to a box of endpoints and add its gradient
to a link field. This operation preserves the curl. A pure gradient
contributes only through two opposite faces of the translating box.
The comparison with the average field uses only the curl on the
translation paths. All estimates are local on the cover, so they also
apply to complex waves which grow outside the box.
-/

noncomputable section
set_option autoImplicit false

open Finset

namespace Mettapedia.QuantumTheory.YangMills.MaxwellSmoothedGauge

variable {X ι E : Type*} [AddCommMonoid X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → X) (b : ℕ)

def mean (f : ℕ → E) := (b : ℝ)⁻¹ • ∑ n ∈ range b, f n

lemma mean_const (hb : 0 < b) (v : E) : mean b (fun _ => v) = v := by
  have h : (b : ℝ) ≠ 0 := by positivity
  simp [mean, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h]

lemma mean_add (f g : ℕ → E) :
    mean b (fun n => f n + g n) = mean b f + mean b g := by
  simp only [mean, sum_add_distrib, smul_add]

lemma mean_sub (f g : ℕ → E) :
    mean b (fun n => f n - g n) = mean b f - mean b g := by
  simp only [mean, sum_sub_distrib, smul_sub]

lemma norm_mean_le (hb : 0 < b) {f : ℕ → E} {C : ℝ} (hf : ∀ n < b, ‖f n‖ ≤ C) :
    ‖mean b f‖ ≤ C := by
  have h : 0 < (b : ℝ) := by positivity
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
  exact (norm_sum_le _ _).trans (by
    simpa using sum_le_sum (s := range b) (fun n hn => hf n (mem_range.mp hn)))

def box (P : X → Prop) : List ι → X → Prop
  | [], x => P x
  | i :: l, x => ∀ n ≤ b, box P l (x + n • e i)

def average (f : X → E) : List ι → X → E
  | [], x => f x
  | i :: l, x => mean b fun n => average f l (x + n • e i)

def D (φ : X → E) (x : X) (μ : ι) := φ (x + e μ) - φ x

def line (v : X → ι → E) (x : X) (i : ι) (n : ℕ) :=
  ∑ k ∈ range n, v (x + k • e i) i

def potential (v : X → ι → E) : List ι → X → E
  | [], _ => 0
  | i :: l, x => mean b fun n =>
      line e v x i n + potential v l (x + n • e i)

def smooth (v : X → ι → E) (l : List ι) (x : X) (μ : ι) :=
  v x μ + D e (potential e b v l) x μ

def curvature (v : X → ι → E) (x : X) (i μ : ι) :=
  v x μ + v (x + e μ) i - v (x + e i) μ - v x i

omit [NormedSpace ℝ E] in
lemma telescope (φ : X → E) (x : X) (μ : ι) (n : ℕ) :
    line e (D e φ) x μ n = φ (x + n • e μ) - φ x := by
  have h := sum_range_sub (fun k : ℕ => φ (x + k • e μ)) n
  simpa only [line, D, succ_nsmul, ← add_assoc, zero_smul, add_zero] using h

lemma potential_gradient (hb : 0 < b) (φ : X → E) (l : List ι) (x : X) :
    potential e b (D e φ) l x = average e b φ l x - φ x := by
  induction l generalizing x with
  | nil => simp [potential, average]
  | cons i l ih =>
    simp only [potential, telescope, ih, average]
    rw [show (fun n : ℕ => φ (x+n • e i) - φ x +
        (average e b φ l (x+n • e i) - φ (x+n • e i))) =
        (fun n : ℕ => average e b φ l (x+n • e i) - φ x) by funext; abel,
      mean_sub, mean_const b hb]

lemma potential_add (u v : X → ι → E) (l : List ι) (x : X) :
    potential e b (u+v) l x = potential e b u l x + potential e b v l x := by
  induction l generalizing x with
  | nil => simp [potential]
  | cons i l ih =>
    simp only [potential, line, Pi.add_apply, sum_add_distrib, ih, mean_add]
    abel

theorem smooth_add_gradient (hb : 0 < b) (v : X → ι → E) (φ : X → E)
    (l : List ι) (x : X) (μ : ι) :
    smooth e b (v + D e φ) l x μ = smooth e b v l x μ + D e (average e b φ l) x μ := by
  simp only [smooth, D, Pi.add_apply, potential_add, potential_gradient e b hb]
  abel

theorem curvature_smooth (v : X → ι → E) (l : List ι) :
    curvature e (smooth e b v l) = curvature e v := by
  funext x i μ
  have h : x + e μ + e i = x + e i + e μ := by ac_rfl
  simp only [curvature, smooth, D, h]
  abel

lemma box_center (P : X → Prop) {l : List ι} {x : X} (h : box e b P l x) : P x := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [box] at h
    exact ih (by simpa using h 0 (Nat.zero_le _))

lemma average_bound (hb : 0 < b) (φ : X → E) {l : List ι} {x : X} {A : ℝ}
    (h : box e b (fun y => ‖φ y‖ ≤ A) l x) :
    ‖average e b φ l x‖ ≤ A := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih =>
    rw [box] at h
    exact norm_mean_le b hb fun n hn => ih (h n hn.le)

/-- The difference of translates in direction μ sees only the two end faces. -/
theorem boundary (hb : 0 < b) (φ : X → E) {l : List ι} {x : X} {A : ℝ} {μ : ι}
    (hμ : μ ∈ l) (h : box e b (fun y => ‖φ y‖ ≤ A) l x) :
    ‖D e (average e b φ l) x μ‖ ≤ 2*A/b := by
  induction l generalizing x with
  | nil => simp at hμ
  | cons i l ih =>
    rw [box] at h
    have swap (n : ℕ) : x + e μ + n • e i = x + n • e i + e μ := by ac_rfl
    simp only [D, average, ← mean_sub, swap]
    rcases List.mem_cons.mp hμ with rfl | hm
    · change ‖(b : ℝ)⁻¹ • line e (D e (average e b φ l)) x μ b‖ ≤ _
      rw [telescope, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (average_bound e b hb φ (h b le_rfl))
        (average_bound e b hb φ (by simpa using h 0 (Nat.zero_le _)))
    · exact norm_mean_le b hb fun n hn => ih hm (h n hn.le)

omit [NormedSpace ℝ E] in
lemma strip (v : X → ι → E) (x : X) (i μ : ι) (n : ℕ) :
    v x μ + line e v (x + e μ) i n - line e v x i n - v (x+n • e i) μ =
      ∑ k ∈ range n, curvature e v (x+k • e i) i μ := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have swap : x + n • e i + e μ = x + e μ + n • e i := by ac_rfl
    rw [sum_range_succ, ← ih]
    simp only [line, sum_range_succ, curvature, succ_nsmul, ← add_assoc, swap]
    abel

lemma cons_error (hb : 0 < b) (v : X → ι → E) (x : X) (i μ : ι) (l : List ι) :
    smooth e b v (i :: l) x μ - average e b (fun y => v y μ) (i :: l) x =
      mean b (fun n =>
        (∑ k ∈ range n, curvature e v (x+k • e i) i μ) +
        (smooth e b v l (x+n • e i) μ - average e b (fun y => v y μ) l (x+n • e i))) := by
  have swap (n : ℕ) : x + e μ + n • e i = x + n • e i + e μ := by ac_rfl
  simp only [← strip, smooth, D, average, potential, swap, mean_add, mean_sub,
    mean_const b hb]
  abel

theorem difference (hb : 0 < b) (v : X → ι → E) {l : List ι} {x : X} (μ : ι)
    {C : ℝ} (hC : 0 ≤ C)
    (h : box e b (fun y => ∀ i, ‖curvature e v y i μ‖ ≤ C) l x) :
    ‖smooth e b v l x μ - average e b (fun y => v y μ) l x‖ ≤ l.length * (b : ℝ) * C := by
  induction l generalizing x with
  | nil => simp [smooth, D, potential, average]
  | cons i l ih =>
    rw [box] at h
    rw [cons_error e b hb]
    apply norm_mean_le b hb
    intro n hn
    refine (norm_add_le _ _).trans ?_
    have ht : ‖∑ k ∈ range n, curvature e v (x+k • e i) i μ‖ ≤ (b:ℝ)*C := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C) ?_).trans ?_)
      · intro k hk
        exact box_center e b _ (h k ((mem_range.mp hk).trans hn).le) i
      · simp only [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hC
    refine (add_le_add ht (ih (h n hn.le))).trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- The transformation is computed on the given field alone. Its size may be
estimated in any decomposition into a regular field and a gradient. -/
theorem smooth_bound (hb : 0 < b) (u : X → ι → E) (φ : X → E)
    {l : List ι} {x : X} {μ : ι} (hμ : μ ∈ l)
    {A C T : ℝ} (hC : 0 ≤ C)
    (hu : box e b (fun y => ‖u y μ‖ ≤ A) l x)
    (hc : box e b (fun y => ∀ i, ‖curvature e u y i μ‖ ≤ C) l x)
    (ht : box e b (fun y => ‖φ y‖ ≤ T) l x) :
    ‖smooth e b (u + D e φ) l x μ‖ ≤ A + l.length * (b : ℝ) * C + 2*T/b := by
  rw [smooth_add_gradient e b hb]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (boundary e b hb φ hμ ht)
  let a := average e b (fun y => u y μ) l x
  simpa only [add_sub_cancel] using
    (norm_add_le a (smooth e b u l x μ - a)).trans
      (add_le_add (average_bound e b hb (fun y => u y μ) hu) (difference e b hb u μ hC hc))

/-- The four-dimensional first-order scaling estimate with explicit constants. -/
theorem four (hb : 0 < b) (u : X → ι → E) (φ : X → E)
    {l : List ι} {x : X} {μ : ι} (hμ : μ ∈ l) (hl : l.length = 4)
    {A C T : ℝ} (hC : 0 ≤ C)
    (hu : box e b (fun y => ‖u y μ‖ ≤ A/b) l x)
    (hc : box e b (fun y => ∀ i, ‖curvature e u y i μ‖ ≤ C/(b:ℝ)^2) l x)
    (ht : box e b (fun y => ‖φ y‖ ≤ T) l x) :
    ‖smooth e b (u + D e φ) l x μ‖ ≤ (A + 4*C + 2*T)/b := by
  refine (smooth_bound e b hb u φ hμ (by positivity) hu hc ht).trans ?_
  rw [hl]
  have h : (0 : ℝ) < b := by positivity
  apply le_of_eq
  push_cast
  field_simp

open StrongCouplingCrossing WilsonMaxwellBlock

/-- On the periodic lattice the gauge change leaves every Maxwell face unchanged. -/
theorem torus {d n : ℕ} (u : Link d n → E) (l : List (Fin d)) :
    curl (fun a : Link d n =>
      smooth (step (n := n)) b (fun y i => u (y,i)) l a.1 a.2) = curl u := by
  funext p
  exact congrFun (congrFun (congrFun
    (curvature_smooth (step (n := n)) b (fun y i => u (y,i)) l)
      p.1) p.2.1.2) p.2.1.1

end Mettapedia.QuantumTheory.YangMills.MaxwellSmoothedGauge
