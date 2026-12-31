import Mettapedia.Analysis.StableCorrection
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A common correction for a family of contractions

Zero sums on periodic orbits imply an exact difference on every
point reached from a reference fixed point, for all choices of the
next map. The primitive is the convergent series for just the reference
map. A quantitative estimate for open paths also works with errors in
the periodic tests and does not require boundedness of the state space.
-/

set_option autoImplicit false
noncomputable section

open Function Filter Topology
open scoped NNReal

namespace Mettapedia.Analysis.StableCorrection

variable {X E I : Type*} [MetricSpace X] [NormedAddCommGroup E]

def terminal (T : I → X → X) : List I → X → X
  | [], x => x
  | i :: p, x => terminal T p (T i x)

def cost (T : I → X → X) (A : I → X → E) : List I → X → E
  | [], _ => 0
  | i :: p, x => A i x + cost T A p (T i x)

variable {T : I → X → X} {A : I → X → E} {q L : ℝ} {a : I} {o : X}

omit [MetricSpace X] in
theorem terminal_append (p w : List I) (x : X) :
    terminal T (p ++ w) x = terminal T w (terminal T p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih => exact ih (T i x)

omit [MetricSpace X] in
theorem cost_append (p w : List I) (x : X) :
    cost T A (p ++ w) x = cost T A p x + cost T A w (terminal T p x) := by
  induction p generalizing x with
  | nil => simp [cost,terminal]
  | cons i p ih => simp only [List.cons_append,cost,terminal,ih,add_assoc]

structure Family (T : I → X → X) (A : I → X → E) (q L : ℝ) : Prop where
  rate : 0 ≤ q
  lt : q < 1
  nonneg : 0 ≤ L
  move : ∀ i x y, dist (T i x) (T i y) ≤ q * dist x y
  read : ∀ i x y, ‖A i x - A i y‖ ≤ L * dist x y

namespace Family

theorem single (h : Family T A q L) (i : I) :
    Local (T i) (A i) (fun _ _ => True) q L :=
  ⟨h.rate,h.lt,h.nonneg,fun _ _ _ => trivial,fun x y _ => h.move i x y,fun x y _ => h.read i x y⟩

theorem contract (h : Family T A q L) (p : List I) (x y : X) :
    dist (terminal T p x) (terminal T p y) ≤ q ^ p.length * dist x y := by
  induction p generalizing x y with
  | nil => simp [terminal]
  | cons i p ih =>
    rw [terminal, terminal, List.length_cons, pow_succ, mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left (h.move i x y) (pow_nonneg h.rate _))

theorem variation (h : Family T A q L) (p : List I) (x y : X) :
    ‖cost T A p x - cost T A p y‖ ≤ L / (1 - q) * dist x y := by
  have hp := sub_pos.mpr h.lt
  have hL := h.nonneg
  induction p generalizing x y with
  | nil => simp only [cost,sub_self,norm_zero]; positivity
  | cons i p ih =>
    rw [cost,cost,add_sub_add_comm]
    refine ((norm_add_le _ _).trans (add_le_add (h.read i x y)
      ((ih _ _).trans (mul_le_mul_of_nonneg_left (h.move i x y) (by positivity))))).trans_eq ?_
    field_simp
    ring

theorem contraction (h : Family T A q L) {p : List I} (hp : p ≠ []) :
    ContractingWith ⟨q,h.rate⟩ (terminal T p) := by
  refine ⟨show q < 1 from h.lt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (h.contract p x y).trans
  cases p with
  | nil => contradiction
  | cons i p =>
    rw [List.length_cons, pow_succ]
    have hq := pow_le_one₀ h.rate h.lt.le (n := p.length)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hq h.rate).trans_eq (one_mul _)) dist_nonneg

variable [CompleteSpace X]

/-- A displacement bound on any finite word, using only the test on
the periodic point of that same word. -/
theorem open_cost (h : Family T A q L) {p : List I} {ε : ℝ}
    (hper : ∀ x, terminal T p x = x → ‖cost T A p x‖ ≤ ε) (x : X) :
    ‖cost T A p x‖ ≤ ε + L / (1 - q) * (dist x (terminal T p x) / (1 - q)) := by
  by_cases hp : p = []
  · subst p
    simpa [terminal] using hper x rfl
  have : Nonempty X := ⟨x⟩
  have hc := h.contraction hp
  let y := ContractingWith.fixedPoint _ hc
  have hy : terminal T p y = y := hc.fixedPoint_isFixedPt
  have hh : dist x y ≤ dist x (terminal T p x) / (1 - q) :=
    hc.dist_le_of_fixedPoint x hy
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (cost T A p y)).trans (add_le_add
    ((h.variation p x y).trans
      (mul_le_mul_of_nonneg_left hh (div_nonneg h.nonneg (sub_nonneg.mpr h.lt.le))))
    (hper _ hy))

omit [CompleteSpace X] [MetricSpace X] in
lemma repeated_terminal (a : I) (x : X) (k : ℕ) :
    terminal T (List.replicate k a) x = (T a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,terminal,ih,iterate_succ_apply]

omit [CompleteSpace X] [MetricSpace X] in
lemma repeated_cost (a : I) (x : X) (k : ℕ) :
    cost T A (List.replicate k a) x = ∑ j ∈ Finset.range k, A a ((T a)^[j] x) := by
  induction k generalizing x with
  | zero => simp [cost]
  | succ k ih =>
    rw [List.replicate_succ, cost, ih, Finset.sum_range_succ']
    simp only [iterate_succ_apply,iterate_zero_apply,add_comm]

variable [CompleteSpace E]

omit [CompleteSpace X] [CompleteSpace E] in
lemma reference (h : Family T A q L) (ho : T a o = o) (ha : A a o = 0)
    (x : X) (k : ℕ) :
    ‖A a ((T a)^[k] x)‖ ≤ L * dist x o * q ^ k := by
  have he : (T a)^[k] o = o := (show IsFixedPt (T a) o from ho).iterate k
  simpa only [he,ha,sub_zero] using (h.single a).difference (x := x) (y := o) trivial k

/-- Returning close to the fixed point with a long constant suffix
identifies the sum on a word. -/
theorem sum_from_fixed (h : Family T A q L) (ho : T a o = o)
    (hper : ∀ p x, terminal T p x = x → cost T A p x = 0) (p : List I) :
    cost T A p o + correction (T a) (A a) (terminal T p o) = 0 := by
  have ha : A a o = 0 := by
    simpa [cost] using hper [a] o (by simpa [terminal])
  let y := terminal T p o
  have hs := (series h.rate h.lt (h.reference ho ha y)).1
  have he : Tendsto (fun k => ‖cost T A p o + cost T A (List.replicate k a) y‖)
      atTop (𝓝 ‖cost T A p o + correction (T a) (A a) y‖) := by
    simp only [repeated_cost]
    exact (hs.hasSum.tendsto_sum_nat.const_add _).norm
  have hh : Tendsto (fun k : ℕ =>
      L / (1 - q) * (q ^ k * dist o y / (1 - q))) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div,mul_zero] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one h.rate h.lt).mul_const (dist o y)).div_const
        (1 - q)).const_mul (L / (1 - q))
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto he hh
  filter_upwards with k
  let z := List.replicate k a
  have hp := h.open_cost (p := p ++ z) (ε := 0)
    (fun x hx => by rw [hper _ x hx,norm_zero]) o
  rw [cost_append,terminal_append,zero_add] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr h.lt.le))
      (div_nonneg h.nonneg (sub_nonneg.mpr h.lt.le)))
  have ht := h.contract z o y
  have hz : terminal T z o = o :=
    (repeated_terminal a o k).trans ((show IsFixedPt (T a) o from ho).iterate k)
  rw [hz,show z.length = k from List.length_replicate] at ht
  exact ht

/-- All the maps use one primitive on the entire orbit. -/
theorem common (h : Family T A q L) (ho : T a o = o)
    (hper : ∀ p x, terminal T p x = x → cost T A p x = 0) (p : List I) (i : I) :
    A i (terminal T p o) = correction (T a) (A a) (terminal T p o) -
      correction (T a) (A a) (T i (terminal T p o)) := by
  have hp := h.sum_from_fixed ho hper p
  have hi := h.sum_from_fixed ho hper (p ++ [i])
  simp only [cost_append,terminal_append,cost,terminal,add_zero] at hi
  rw [add_assoc, ← hp] at hi
  exact eq_sub_iff_add_eq.mpr (add_left_cancel hi)

omit [CompleteSpace X] in
lemma correction_dist (h : Family T A q L) (ho : T a o = o) (ha : A a o = 0)
    (x y : X) :
    ‖correction (T a) (A a) x - correction (T a) (A a) y‖ ≤ L / (1 - q) * dist x y := by
  have hs u := (series h.rate h.lt (h.reference ho ha u)).1
  unfold correction
  rw [← (hs x).tsum_sub (hs y)]
  exact (series h.rate h.lt
    ((h.single a).difference (x := x) (y := y) trivial)).2.trans_eq (by ring)

/-- A perturbed step near a reachable point, with no bound on the
word length. Both the current displacement and the local error of
the step are in the original metric. -/
theorem perturbed (h : Family T A q L) (ho : T a o = o)
    (hper : ∀ p x, terminal T p x = x → cost T A p x = 0) (p : List I) (i : I) (x y : X) :
    let F := correction (T a) (A a)
    ‖F x - A i x - F y‖ ≤ L / (1 - q) * (2 * dist x (terminal T p o) + dist (T i x) y) := by
  let F := correction (T a) (A a)
  let u := terminal T p o
  have ha : A a o = 0 := by
    simpa [cost] using hper [a] o (by simpa [terminal])
  have hid : F x - A i x - F y = (F x - F u) - (A i x - A i u) + (F (T i u) - F y) := by
    rw [show A i u = F u - F (T i u) from h.common ho hper p i]
    abel
  have ht := (dist_triangle (T i u) (T i x) y).trans
    (add_le_add (h.move i u x) (le_refl _))
  rw [dist_comm u x] at ht
  dsimp only
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h.correction_dist ho ha x u) (h.read i x u)))
    ((h.correction_dist ho ha (T i u) y).trans
      (mul_le_mul_of_nonneg_left ht (div_nonneg h.nonneg (sub_nonneg.mpr h.lt.le))))).trans_eq ?_)
  have hp := sub_pos.mpr h.lt
  dsimp only [u]
  field_simp
  ring

end Family
end Mettapedia.Analysis.StableCorrection
