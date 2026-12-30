import Mettapedia.Analysis.PowerInsertions
import Mettapedia.Analysis.FrozenDeterminant

/-!
# Local cost of closed products of long matrix runs

In a trace, read a bounded patch at each junction between consecutive
runs. Delete the junctions whose patches meet a specified site.
The lost positive mass is bounded by the number of such junction
locations times the number of runs times the product of the row budgets.
No factor from the number of slots in the ambient volume occurs.
-/

set_option autoImplicit false
noncomputable section

open Finset Matrix

namespace Mettapedia.Analysis.PowerInsertions

open LocalizedLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {a b : ℝ}

omit [DecidableEq ι] in
lemma Budget.mono (h : Budget A a) (hle : a ≤ b) : Budget A b :=
  ⟨h.pos, fun i => (h.cost i).trans hle⟩

omit [DecidableEq ι] in
lemma Budget.scale (h : Budget A a) (hb : 0 ≤ b) : Budget (b • A) (b*a) := by
  constructor
  · intro i j
    exact mul_nonneg hb (h.pos _ _)
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.cost i) hb

lemma Budget.pow (h : Budget A a) (ha : 0 ≤ a) (n : ℕ) :
    Budget (A^n) (a^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    constructor
    · intro i j
      simp only [Matrix.one_apply]
      split <;> simp
    intro i
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h ha

variable (F : Finset ι)

lemma Budget.delete (h : Budget A a) : Budget (keep F * A) a := by
  constructor
  · intro i j
    rw [keep, diagonal_mul]
    split <;> simp [h.pos]
  intro i
  simp only [keep, diagonal_mul, ← Finset.mul_sum]
  split
  · rw [zero_mul]
    exact (sum_nonneg fun j _ => h.pos i j).trans (h.cost i)
  simpa using h.cost i

lemma Budget.visit (h : Budget A a) :
    0 ≤ ((1-keep F)*A).trace ∧ ((1-keep F)*A).trace ≤ F.card * a := by
  rw [frozen_trace]
  refine ⟨sum_nonneg fun i _ => h.pos _ _, ?_⟩
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ =>
    (single_le_sum (f := A i) (fun j _ => h.pos i j) (mem_univ i)).trans (h.cost i)

lemma Budget.visit_after (h : Budget A a) (g : Budget B b) (ha : 0 ≤ a) :
    let loss := (A*B).trace - (A*(keep F * B)).trace
    0 ≤ loss ∧ loss ≤ F.card * (b*a) := by
  dsimp only
  rw [trace_mul_comm A, trace_mul_comm A, ← trace_sub, Matrix.mul_assoc]
  simpa only [Matrix.sub_mul, Matrix.one_mul] using (g.mul h ha).visit F

def partialLoss (A B : Mat ι) (m : ℕ) :=
  (A^m * B).trace - ((keep F * A)^m * B).trace

lemma Budget.partial (h : Budget A a) (g : Budget B b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) :
    0 ≤ partialLoss F A B m ∧
    partialLoss F A B m ≤ m * (F.card : ℝ) * (a^m*b) := by
  induction m generalizing B b with
  | zero => simp [partialLoss]
  | succ m ih =>
    have h₁ := ih (h.mul g hb) (mul_nonneg ha hb)
    have h₂ := ((h.delete F).pow ha m).visit_after F (h.mul g hb) (by positivity)
    have he : partialLoss F A B (m+1) =
        partialLoss F A (A*B) m +
        (((keep F * A)^m * (A*B)).trace - ((keep F * A)^m * (keep F * (A*B))).trace) := by
      simp only [partialLoss, pow_succ, Matrix.mul_assoc]
      abel
    rw [he]
    refine ⟨add_nonneg h₁.1 h₂.1, (add_le_add h₁.2 h₂.2).trans_eq ?_⟩
    rw [Nat.cast_succ, pow_succ]
    ring

/-- The two traces differ by the total mass of closed paths visiting a
specified set at least once, counting each path only once. -/
def loss (A B : Mat ι) (m : ℕ) :=
  (A^m * B).trace - ((keep F * A)^m * (keep F * B)).trace

theorem Budget.closed (h : Budget A a) (g : Budget B b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) :
    0 ≤ loss F A B m ∧ loss F A B m ≤ (m+1 : ℝ) * F.card * (a^m*b) := by
  have h₁ := h.partial F g ha hb m
  have h₂ := ((h.delete F).pow ha m).visit_after F g (by positivity)
  have he : loss F A B m = partialLoss F A B m +
      (((keep F * A)^m * B).trace - ((keep F * A)^m * (keep F * B)).trace) := by
    unfold loss partialLoss
    abel
  rw [he]
  refine ⟨add_nonneg h₁.1 h₂.1, (add_le_add h₁.2 h₂.2).trans_eq ?_⟩
  ring

/-- Cut a power into full runs of length l and one final run, charging
one support reserve per run. -/
def localCost (X : ℕ → Mat ι) (z : ℝ) (l n : ℕ) :=
  loss F (z • X l) (z • X (n%l)) (n/l)

variable {l : ℕ} {u z d : ℝ}

/-- Once the length l pays for the read reserve, long-loop estimates
are uniform in the size of the underlying space. -/
theorem localCost_le {X : ℕ → Mat ι} (h : ∀ n : ℕ, Budget (X n) (b * a^n))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hu : a ≤ u) (hp : z * b * a^l ≤ u^l) (n : ℕ) :
    0 ≤ localCost F X z l n ∧
      localCost F X z l n ≤ (n+1 : ℝ) * F.card * (z*b) * u^n := by
  have hu' := ha.trans hu
  have h₁ := ((h l).scale hz).mono (by rwa [← mul_assoc] : z * (b * a^l) ≤ u^l)
  have h₂ := ((h (n%l)).scale hz).mono (show z * (b * a^(n%l)) ≤ z * b * u^(n%l) by
    rw [← mul_assoc]
    gcongr)
  have h₃ := h₁.closed F h₂ (by positivity) (by positivity) (n/l)
  refine ⟨h₃.1, h₃.2.trans ?_⟩
  calc
    _ = ((n/l : ℕ) + 1 : ℝ) * F.card * (z*b) * u^n := by
      rw [← pow_mul]
      have he := Nat.div_add_mod n l
      conv_rhs => rhs; rw [← he, pow_add]
      ring
    _ ≤ _ := by gcongr; exact Nat.div_le_self _ _

theorem insertion_cost {R : ℕ → Mat ι} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hR : ∀ n : ℕ, Budget (R n) (b * a^n)) (hB : Budget B d)
    (hz : 0 ≤ z) (hu : a+b*d ≤ u) (hp : z * b * (a+b*d)^l ≤ u^l)
    (n : ℕ) :
    0 ≤ localCost F (series R B) z l n ∧
      localCost F (series R B) z l n ≤ (n+1 : ℝ) * F.card * (z*b) * u^n :=
  localCost_le F (budget ha hb hd hR hB) (by positivity) hb hz hu hp n

lemma factor_le {v : ℝ} (hu : 0 ≤ u) (hv : u < v) (n : ℕ) :
    (n+1 : ℝ) * u^n ≤ (v/(v-u)) * v^n := by
  have hp := hu.trans_lt hv
  have h : (n+1 : ℝ) * u^n ≤ ∑ j ∈ range (n+1), v^j * u^(n-j) := by
    calc
      _ = ∑ _j ∈ range (n+1), u^n := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        conv_lhs => arg 2; rw [← Nat.add_sub_of_le hn]
        rw [pow_add]
        gcongr
  refine h.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hv)]
  have he := geom_sum₂_mul v u (n+1)
  rw [Nat.add_sub_cancel] at he
  rw [he, pow_succ' v]
  exact sub_le_self _ (by positivity)

/-- Absolute mass of all local returns of length greater than l, including
any scalar trace coefficients bounded by one. -/
theorem insertion_tail {R : ℕ → Mat ι} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hR : ∀ n : ℕ, Budget (R n) (b * a^n)) (hB : Budget B d)
    (hz : 0 ≤ z) (hu : a+b*d ≤ u) (hp : z * b * (a+b*d)^l ≤ u^l)
    {v : ℝ} (hv : u < v) (hv' : v < 1)
    {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    let f := fun n => |c (l+1+n)| * localCost F (series R B) z l (l+1+n)
    Summable f ∧ (∑' n, f n) ≤ (F.card : ℝ) * (z*b) * (v/(v-u)) * v^(l+1) / (1-v) := by
  intro f
  have hu' : 0 ≤ u := le_trans (by positivity) hu
  have hv₀ := hu'.trans hv.le
  let C := (F.card : ℝ) * (z*b) * (v/(v-u)) * v^(l+1)
  have he (n : ℕ) : 0 ≤ f n ∧ f n ≤ C * v^n := by
    have hh := insertion_cost F ha hb hd hR hB hz hu hp (l+1+n)
    refine ⟨mul_nonneg (abs_nonneg _) hh.1, ?_⟩
    refine (mul_le_of_le_one_left hh.1 (hc _)).trans (hh.2.trans ?_)
    calc
      _ = (F.card : ℝ) * (z*b) * (((l+1+n : ℕ) + 1 : ℝ) * u^(l+1+n)) := by ring
      _ ≤ (F.card : ℝ) * (z*b) * (v/(v-u) * v^(l+1+n)) :=
        mul_le_mul_of_nonneg_left (factor_le hu' hv _) (by positivity)
      _ = C * v^n := by rw [pow_add v (l+1)]; unfold C; ring
  have hs := (summable_geometric_of_lt_one hv₀ hv').mul_left C
  have hf := Summable.of_nonneg_of_le (fun n => (he n).1) (fun n => (he n).2) hs
  refine ⟨hf, (hf.tsum_le_tsum (fun n => (he n).2) hs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hv₀ hv', ← div_eq_mul_inv]

end Mettapedia.Analysis.PowerInsertions
