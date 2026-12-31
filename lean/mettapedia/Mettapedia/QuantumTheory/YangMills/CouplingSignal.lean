import Mettapedia.Analysis.PeriodicCorrection
import Mettapedia.QuantumTheory.YangMills.CouplingCorrection

/-!
# Detecting drift from a shared finite-volume measurement

Compare two clocks at the earlier of their stopping indices. An upper
bound on a common observable then bounds the other terminal coupling
by coercivity. A logarithmically growing discrepancy between the clocks
is impossible. For periodic schedules this test, together with the
contraction of the state update, gives one correction for every word.

The pressure estimates on the actual measures enter separately.
-/

set_option autoImplicit false
noncomputable section

open Real Mettapedia.Analysis.StableCorrection

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift.Signal

/-- Two crude log-integral estimates, at a volume and its sixteenfold
dilate. Both measurements use the same vacuum coefficient per site. -/
def Boxes (x V f g v E : ℝ) : Prop :=
  -(9 * V - 3) / 2 * log x - E ≤ f - v * V ∧
  f - v * V ≤ -(9 * V - 9) / 2 * log x + E ∧
  -(9 * (16 * V) - 3) / 2 * log x - E ≤ g - v * (16 * V) ∧
  g - v * (16 * V) ≤ -(9 * (16 * V) - 9) / 2 * log x + E

variable {x V f g v E : ℝ}

theorem defect (h : Boxes x V f g v E) :
    39/2 * log x - 17 * E ≤ 16 * f - g ∧ 16 * f - g ≤ 141/2 * log x + 17 * E := by
  obtain ⟨hl,hu,hl',hu'⟩ := h
  constructor
  · linear_combination 16 * hl + hu'
  · linear_combination 16 * hu + hl'

/-- The measured functions are indexed by the initial coupling and the
number of completed groups. Only the clock error may depend on the
particular periodic schedule, and it must be bounded before the start. -/
structure Test (f g : ℝ → ℕ → ℝ) (V K E d c : ℝ) : Prop where
  hK : 1 ≤ K
  hE : 0 ≤ E
  starts : ∃ β₀ H : ℝ, ∀ β ≥ β₀, ∃ n : ℕ, ∃ B v : ℕ → ℝ, B n ≤ K ∧
    ∀ j ≤ n, 1 ≤ B j ∧ Boxes (B j) V (f β j) (g β j) (v j) E ∧
      |β + c * log β - j * d - (B j + c * log (B j))| ≤ H

variable {K β d c c' y v' H H' : ℝ}

def logBound (K E : ℝ) := log K + (141 * log K + 68 * E) / 39

theorem at_stop (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hx : Boxes x V f g v E) (hy : Boxes y V f g v' E) (h : x ≤ K ∨ y ≤ K)
    (hx' : 1 ≤ x) (hy' : 1 ≤ y) :
    log x ≤ logBound K E ∧ log y ≤ logBound K E := by
  have hp := Real.log_nonneg hK
  obtain ⟨hl,hu⟩ := defect hx
  obtain ⟨hl',hu'⟩ := defect hy
  unfold logBound
  rcases h with h | h
  · have hh := Real.log_le_log (zero_lt_one.trans_le hx') h
    constructor <;> linarith
  · have hh := Real.log_le_log (zero_lt_one.trans_le hy') h
    constructor <;> linarith

def allowance (K E c H : ℝ) := H + (exp (logBound K E) + |c| * logBound K E)

lemma clock_bound {z : ℝ} (hx : 1 ≤ x) (hl : log x ≤ logBound K E)
    (hc : |z - (x + c * log x)| ≤ H) : |z| ≤ allowance K E c H := by
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at he
  have hh := abs_add_le (z - (x + c * log x)) (x + c * log x)
  rw [sub_add_cancel] at hh
  refine hh.trans (add_le_add hc ?_)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx), abs_of_nonneg (zero_le_one.trans hx)]
  exact add_le_add he (mul_le_mul_of_nonneg_left hl (abs_nonneg _))

variable {f₀ g₀ : ℝ → ℕ → ℝ}

/-- The two tests can have completely different starting thresholds,
stopping times, vacuum terms and error allowances. -/
theorem Test.unique (h : Test f₀ g₀ V K E d c) (h' : Test f₀ g₀ V K E d c') : c = c' := by
  obtain ⟨β₀,H,hs⟩ := h.starts
  obtain ⟨β₁,H',hs'⟩ := h'.starts
  by_contra hc
  have ht := abs_pos.mpr (sub_ne_zero.mpr hc)
  let J := allowance K E c H + allowance K E c' H'
  let β := max (max β₀ β₁) (Real.exp (J / |c-c'| + 1))
  obtain ⟨n,B,u,hn,hh⟩ := hs β ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨m,B',u',hm,hh'⟩ := hs' β ((le_max_right _ _).trans (le_max_left _ _))
  let j := min n m
  have hstop : B j ≤ K ∨ B' j ≤ K := by
    rcases le_total n m with hr | hr
    · left
      simpa only [j,min_eq_left hr] using hn
    · right
      simpa only [j,min_eq_right hr] using hm
  obtain ⟨hx,hp,hz⟩ := hh j (min_le_left _ _)
  obtain ⟨hy,hp',hz'⟩ := hh' j (min_le_right _ _)
  obtain ⟨hl,hl'⟩ := at_stop h.hK h.hE hp hp' hstop hx hy
  have hcmp : |(c-c') * log β| ≤ J := by
    rw [show (c-c') * log β = (β + c * log β - j * d) -
      (β + c' * log β - j * d) by ring]
    exact (abs_sub _ _).trans (add_le_add (clock_bound hx hl hz) (clock_bound hy hl' hz'))
  have hb : J / |c-c'| < log β := by
    have hhβ := Real.log_le_log (Real.exp_pos (J / |c-c'| + 1))
      (show Real.exp (J / |c-c'| + 1) ≤ β from le_max_right _ _)
    rw [Real.log_exp] at hhβ
    linarith
  rw [abs_mul, mul_comm] at hcmp
  exact (not_le.mpr ((div_lt_iff₀ ht).mp hb))
    ((mul_le_mul_of_nonneg_right (le_abs_self _) ht.le).trans hcmp)

variable {X I : Type*} {T : I → X → X} {A : I → X → ℝ} {a : I} {o : X} {χ q L : ℝ}

lemma centered_cost (p : List I) (x : X) :
    cost T (fun i s => A i s - χ) p x = cost T A p x - p.length * χ := by
  induction p generalizing x with
  | nil => simp [cost]
  | cons i p ih =>
    simp only [cost,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

/-- Only periodic schedules need to be tested. Their individual
thresholds and clock errors do not enter the result. -/
theorem periodic (hd : 0 < d) (hbase : Test f₀ g₀ V K E d (χ / d))
    (hp : ∀ p : List I, p ≠ [] → ∀ x, terminal T p x = x →
      Test f₀ g₀ V K E d (cost T A p x / (p.length * d))) :
    ∀ p x, terminal T p x = x → cost T (fun i s => A i s - χ) p x = 0 := by
  intro p x hx
  by_cases hem : p = []
  · simp [hem,cost]
  have hN : (p.length : ℝ) ≠ 0 := by simpa using hem
  have he := (hp p hem x hx).unique hbase
  rw [centered_cost,sub_eq_zero]
  field_simp at he
  exact he

variable [MetricSpace X] [CompleteSpace X]

/-- A common finite-volume signal for all periodic clocks yields
a single approximate difference law along any perturbed trajectory.
There is no error depending on the complexity of the schedule. -/
theorem arbitrary (hd : 0 < d) (hbase : Test f₀ g₀ V K E d (χ / d))
    (hp : ∀ p : List I, p ≠ [] → ∀ x, terminal T p x = x →
      Test f₀ g₀ V K E d (cost T A p x / (p.length * d)))
    (hf : Family T (fun i s => A i s - χ) q L) (ho : T a o = o)
    (p : List I) (i : I) (x y : X) :
    let F := correction (T a) (fun s => A a s - χ)
    ‖F x - (A i x - χ) - F y‖ ≤ L / (1 - q) *
      (2 * dist x (terminal T p o) + dist (T i x) y) :=
  hf.perturbed ho (periodic hd hbase hp) p i x y

/-- Word starting at a specified time and of a specified length. -/
def word (u : ℕ → I) (i : ℕ) : ℕ → List I
  | 0 => []
  | n+1 => u i :: word u (i+1) n

variable {B F : ℕ → ℝ} {s : ℕ → X} {n : ℕ} {u : ℕ → I}
  {δ σ M D P R U : ℝ}

/-- From periodic measurements to a uniform physical scale estimate on
an arbitrary sequence of controls. The auxiliary correction is the cost
of the remaining word starting from the actual current state. Only the
local state error is propagated, with no error per change of control. -/
theorem switched_scale (hd : 0 < d) (hbase : Test f₀ g₀ V K E d (χ / d))
    (hper : ∀ p : List I, p ≠ [] → ∀ x, terminal T p x = x →
      Test f₀ g₀ V K E d (cost T A p x / (p.length * d)))
    (hf : Family T (fun i s => A i s - χ) q L)
    (hδ : 0 < δ) (hσ : 0 < σ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hR : 0 ≤ R) (hU : 0 ≤ U) (diam : ∀ x y : X, dist x y ≤ R)
    (hp : ∀ i ≤ n, 1 ≤ B i)
    (h : ∀ i < n, δ ≤ B i - B (i+1)) (hu : ∀ i < n, B i - B (i+1) ≤ M)
    (hF : ∀ i ≤ n, |F i| ≤ P)
    (hnear : ∀ i < n, dist (T (u i) (s i)) (s (i+1)) ≤ U / B i)
    (he : ∀ i < n, |B i + F i - (B (i+1) + F (i+1)) - d + A (u i) (s i) / B i| ≤
      D * (1 / (B i * B i ^ σ))) :
    let C := L / (1 - q)
    |clock (χ/d) (B 0) (F 0) - clock (χ/d) (B n) (F n) - n*d| ≤
      clockError δ M (χ/d) σ D (C*U) (C*R + |χ|) (C*R + |χ/d| * P) (B n) := by
  let G := fun i x => A i x - χ
  let C := L / (1 - q)
  have hc : 0 ≤ C := div_nonneg hf.nonneg (sub_nonneg.mpr hf.lt.le)
  have hz : ∀ p x, terminal T p x = x → cost T G p x = 0 := periodic hd hbase hper
  have hb (p : List I) (x : X) : |cost T G p x| ≤ C * R := by
    by_cases hn : p = []
    · simp only [hn,cost,abs_zero]
      exact mul_nonneg hc hR
    have : Nonempty X := ⟨x⟩
    have hh := hf.contraction hn
    let y := ContractingWith.fixedPoint _ hh
    have hy : terminal T p y = y := hh.fixedPoint_isFixedPt
    have hd' : ‖cost T G p x - cost T G p y‖ ≤ C * R :=
      (hf.variation p x y).trans (mul_le_mul_of_nonneg_left (diam x y) hc)
    rwa [hz p y hy,sub_zero,Real.norm_eq_abs] at hd'
  let W i := cost T G (word u i (n-i)) (s i)
  refine segment (W := W) (A := fun i => A (u i) (s i)) hd hδ hσ hD
    (mul_nonneg hc hU) (by positivity) (by positivity) hM hp h hu he ?_ ?_ ?_
  · intro i hi
    let p := word u (i+1) (n-(i+1))
    have hh : W i = (A (u i) (s i) - χ) + cost T G p (T (u i) (s i)) := by
      unfold W
      rw [show n-i = n-(i+1)+1 by omega,word,cost]
    rw [hh,add_sub_cancel_left]
    have hv := (hf.variation p (T (u i) (s i)) (s (i+1))).trans
      (mul_le_mul_of_nonneg_left (hnear i hi) hc)
    rw [Real.norm_eq_abs, ← mul_div_assoc] at hv
    exact hv
  · intro i _
    have hh := hb [u i] (s i)
    simp only [cost,G,add_zero] at hh
    simpa only [sub_zero] using (abs_sub_le (A (u i) (s i)) χ 0).trans
      (add_le_add hh (le_refl |χ - 0|))
  · intro i hi
    refine (abs_add_le _ _).trans (add_le_add (hb _ _) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF i hi) (abs_nonneg _)

end Mettapedia.QuantumTheory.YangMills.CouplingDrift.Signal
