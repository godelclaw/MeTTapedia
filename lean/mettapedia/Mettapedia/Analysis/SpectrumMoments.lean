import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing ordered spectra from consecutive power sums

For two nonincreasing sequences, the intervals between corresponding entries
have disjoint interiors whenever their orientations differ. Put a linear
factor at each change of orientation. All intervals then contribute with
the same sign to an integral controlled by the power sums. This gives
a quantitative estimate even at multiple eigenvalues.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
namespace Mettapedia.Analysis.SpectrumMoments

private inductive Test : ℕ → (ℝ → ℝ) → Prop
  | start {s : ℝ} (hs : |s| ≤ 1) : Test 0 (fun _ => s)
  | keep {n f} : Test n f → Test (n+1) f
  | turn {n f} (r : ℝ) (hr : |r| ≤ 1) : Test n f → Test (n+1) (fun t => (r-t) * f t)

private lemma Test.cont {n : ℕ} {f : ℝ → ℝ} (hf : Test n f) : Continuous f := by
  induction hf with
  | start => exact continuous_const
  | keep _ ih => exact ih
  | turn _ _ _ ih => exact (continuous_const.sub continuous_id).mul ih

private def area (x y : ℕ → ℝ) (N m : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ range N, ∫ t in y i..x i, t ^ m * f t

/-- Power sum on an initial segment, including multiplicity. -/
def power (x : ℕ → ℝ) (N m : ℕ) := ∑ i ∈ range N, x i ^ m

private lemma Test.estimate {n : ℕ} {f : ℝ → ℝ} (hf : Test n f)
    (x y : ℕ → ℝ) (N m : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j ≤ n, |power x N (m+j+1) - power y N (m+j+1)| ≤ ε) :
    |area x y N m f| ≤ 2 ^ n * ε := by
  induction hf generalizing m with
  | @start s hs =>
    have e : area x y N m (fun _ => s) =
        s * ((power x N (m+1) - power y N (m+1)) / ((m : ℝ) + 1)) := by
      unfold area power
      rw [← sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      simp_rw [mul_comm (_ ^ m) s, intervalIntegral.integral_const_mul, integral_pow]
    rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1), pow_zero, one_mul]
    have h₀ := h 0 le_rfl
    simp only [add_zero] at h₀
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      ((div_le_self (abs_nonneg _) (by simp)).trans h₀)
  | @keep n f _ ih =>
    rw [pow_succ]
    apply (ih m (fun j hj => h j (by omega))).trans
    linarith [show 0 ≤ (2:ℝ)^n * ε by positivity]
  | @turn n f r hr hf ih =>
    have e : area x y N m (fun t => (r-t) * f t) =
        r * area x y N m f - area x y N (m+1) f := by
      unfold area
      rw [Finset.mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have hm (p : ℕ) : Continuous fun t => t ^ p * f t := (continuous_id.pow p).mul hf.cont
      have hc : Continuous fun t => r * (t ^ m * f t) := continuous_const.mul (hm m)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hc.intervalIntegrable _ _)
        ((hm (m+1)).intervalIntegrable _ _)]
      congr 1
      funext t
      ring
    rw [e, pow_succ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₁ := ih m (fun j hj => h j (by omega))
    have h₂ := ih (m+1) (fun j hj => by
      rw [show m + 1 + j + 1 = m + (j+1) + 1 by omega]
      exact h (j+1) (by omega))
    have h₃ := mul_le_of_le_one_left (abs_nonneg (area x y N m f)) hr
    linarith

private def dir (a b : ℝ) : ℝ := if b ≤ a then 1 else -1

private lemma turn_point {a b c d : ℝ} (hac : c ≤ a) (hbd : d ≤ b)
    (h : dir a b ≠ dir c d) : max c d ≤ min a b ∧ dir a b = -dir c d := by
  unfold dir at *
  simp only [max_le_iff, le_min_iff]
  split_ifs at * <;> grind

-- The first inequality controls the extension to the right of the first interval.
-- It lets us prepend another interval even if the two overlap.
private def Correct (x y : ℕ → ℝ) (i n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ t h : ℝ, 0 ≤ h → h ≤ 1 → min (x i) (y i) + h ≤ t →
    h ^ n ≤ dir (x i) (y i) * f t) ∧
  ∀ j, i ≤ j → j ≤ i+n → ∀ t h : ℝ, 0 ≤ h → h ≤ 1 →
    min (x j) (y j) + h ≤ t → t ≤ max (x j) (y j) - h →
    h ^ n ≤ dir (x j) (y j) * f t

private lemma choose_test {x y : ℕ → ℝ}
    (hx : Antitone x) (hy : Antitone y)
    (bx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1) (by' : ∀ j, y j ∈ Set.Icc (0:ℝ) 1)
    (i n : ℕ) : ∃ f, Test n f ∧ Correct x y i n f := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun _ => dir (x i) (y i), .start ?_, ?_, ?_⟩
    · unfold dir; split <;> simp
    · intros; unfold dir; split <;> simp
    · intro j hij hji
      have : j = i := by omega
      subst j
      intros; unfold dir; split <;> simp
  | succ n ih =>
    obtain ⟨f, hf, upper, inside⟩ := ih (i+1)
    let r := max (x (i+1)) (y (i+1))
    by_cases h : dir (x i) (y i) = dir (x (i+1)) (y (i+1))
    · -- If the orientations agree, the next interval can overlap this one.
      have good (t u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : min (x i) (y i) + u ≤ t) :
          u ^ (n + 1) ≤ dir (x i) (y i) * f t := by
        rw [h]
        apply (pow_le_pow_of_le_one hu hu' (Nat.le_succ n)).trans
        apply upper t u hu hu'
        exact (add_le_add_left (min_le_min (hx (Nat.le_succ i)) (hy (Nat.le_succ i))) _).trans ht
      refine ⟨_, .keep hf, good, ?_⟩
      intro j hij hji t u hu hu' hl hupp
      rcases hij.eq_or_lt with rfl|hij
      · exact good t u hu hu' hl
      · exact (pow_le_pow_of_le_one hu hu' (Nat.le_succ n)).trans
          (inside j hij (by omega) t u hu hu' hl hupp)
    · obtain ⟨hr, hd⟩ := turn_point (hx (Nat.le_succ i)) (hy (Nat.le_succ i)) h
      have hab : |r| ≤ 1 := by
        have h₀ := (bx (i+1)).1.trans (le_max_left (x (i+1)) (y (i+1)))
        exact (abs_of_nonneg h₀).le.trans (max_le (bx _).2 (by' _).2)
      have good (t u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : r + u ≤ t) :
          u ^ (n + 1) ≤ dir (x i) (y i) * ((r-t) * f t) := by
        have hf' := upper t u hu hu' ((add_le_add_left min_le_max _).trans ht)
        rw [hd, pow_succ, show -dir (x (i+1)) (y (i+1)) * ((r-t) * f t)
            = dir (x (i+1)) (y (i+1)) * f t * (t-r) by ring]
        exact mul_le_mul hf' (by linarith) hu ((pow_nonneg hu n).trans hf')
      refine ⟨_, .turn r hab hf, ?_, ?_⟩
      · intro t u hu hu' ht
        exact good t u hu hu' ((add_le_add_left hr _).trans ht)
      · intro j hij hji t u hu hu' hl hupp
        rcases hij.eq_or_lt with rfl|hij
        · exact good t u hu hu' ((add_le_add_left hr _).trans hl)
        · have hs := inside j hij (by omega) t u hu hu' hl hupp
          have hrj : max (x j) (y j) ≤ r := max_le_max (hx hij) (hy hij)
          rw [pow_succ, show dir (x j) (y j) * ((r-t) * f t)
            = dir (x j) (y j) * f t * (r-t) by ring]
          exact mul_le_mul hs (by linarith) hu ((pow_nonneg hu n).trans hs)

private lemma area_entry {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) (n m : ℕ)
    (hs : ∀ t h : ℝ, 0 ≤ h → h ≤ 1 → min a b + h ≤ t → t ≤ max a b - h →
      h ^ n ≤ dir a b * f t) :
    (|a-b| / 4) ^ (n+1) * (max a b / 2) ^ m ≤ ∫ t in b..a, t ^ m * f t := by
  let p := min a b
  let q := max a b
  let h := |a-b| / 4
  let F := fun t => t ^ m * (dir a b * f t)
  have hc : Continuous F := (continuous_id.pow m).mul (continuous_const.mul hf)
  have hp : 0 ≤ p := le_min ha.1 hb.1
  have hq : q ≤ 1 := max_le ha.2 hb.2
  have h₀ : 0 ≤ h := by unfold h; positivity
  have hd : q - p = 4*h := by
    unfold q p h
    rcases le_total b a with h|h
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hi : (∫ t in b..a, t ^ m * f t) = ∫ t in p..q, F t := by
    unfold p q F dir
    by_cases h : b ≤ a
    · simp [h]
    · have he := le_of_not_ge h
      rw [intervalIntegral.integral_symm]
      simp [max_eq_right he, min_eq_left he, h]
  rw [hi]
  have hF : 0 ≤ᵐ[volume.restrict (Set.Ioc p q)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hu := hs t 0 le_rfl zero_le_one (by rw [add_zero]; exact ht.1.le) (by rw [sub_zero]; exact ht.2)
    exact mul_nonneg (pow_nonneg (hp.trans ht.1.le) m) ((pow_nonneg le_rfl n).trans hu)
  have hsub : q-2*h ≤ q-h := by linarith
  refine le_trans ?_ (intervalIntegral.integral_mono_interval
    (by linarith : p ≤ q-2*h) hsub (by linarith : q-h ≤ q) hF (hc.intervalIntegrable _ _))
  have hl : ∀ t ∈ Set.Icc (q-2*h) (q-h), (q/2)^m * h^n ≤ F t := by
    intro t ht
    have ht₀ := ht.1
    have hq₀ : 0 ≤ q/2 := by linarith
    have htq : q/2 ≤ t := by linarith
    exact mul_le_mul (pow_le_pow_left₀ hq₀ htq m)
      (hs t h h₀ (by linarith) (by change p + h ≤ t; linarith) ht.2)
      (pow_nonneg h₀ _) (pow_nonneg (hq₀.trans htq) _)
  refine le_trans ?_ (intervalIntegral.integral_mono_on hsub
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hl)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  change h ^ (n+1) * (q/2)^m ≤ _
  exact le_of_eq (by ring)

/-- Comparing two sorted lists of length n+1, counting repetitions.
The data consist of n+1 consecutive positive powers starting at m+1. -/
theorem prefix_bound {x y : ℕ → ℝ} (hx : Antitone x) (hy : Antitone y)
    (bx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1) (by' : ∀ j, y j ∈ Set.Icc (0:ℝ) 1)
    {n m : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j ≤ n, |power x (n+1) (m+j+1) - power y (n+1) (m+j+1)| ≤ ε)
    {i : ℕ} (hi : i ≤ n) :
    (|x i-y i| / 4) ^ (n+1) * (max (x i) (y i) / 2) ^ m ≤ 2 ^ n * ε := by
  obtain ⟨f, hf, _, inside⟩ := choose_test hx hy bx by' 0 n
  have hp (j : ℕ) (hj : j ≤ n) := area_entry (bx j) (by' j) hf.cont n m
    (inside j (Nat.zero_le j) (by omega))
  refine (hp i hi).trans (le_trans ?_ ((le_abs_self _).trans (hf.estimate x y (n+1) m he h)))
  unfold area
  apply Finset.single_le_sum _ (mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  intro j hj
  have hp₀ : 0 ≤ max (x j) (y j) := (bx j).1.trans (le_max_left _ _)
  apply le_trans _ (hp j (by have := mem_range.mp hj; omega))
  positivity

/-- The nonzero spectrum of a positive operator of trace one, padded by
zeros if finite. Entries are in descending order. -/
structure Spectrum where
  val : ℕ → ℝ
  sorted : Antitone val
  nonnegative : ∀ i, 0 ≤ val i
  unit : HasSum val 1

namespace Spectrum

variable (x y : Spectrum)

/-- Trace of a positive integral power. -/
def moment (d : ℕ) := ∑' i, x.val i ^ d

lemma mem (i : ℕ) : x.val i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨x.nonnegative i, le_hasSum x.unit i (fun j _ => x.nonnegative j)⟩

lemma sorted_bound (i : ℕ) : ((i:ℝ) + 1) * x.val i ≤ 1 := by
  calc
    _ = ∑ _j ∈ range (i+1), x.val i := by simp
    _ ≤ ∑ j ∈ range (i+1), x.val j :=
      sum_le_sum fun j hj => x.sorted (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ ≤ _ := sum_le_hasSum _ (fun j _ => x.nonnegative j) x.unit

lemma truncation {N m d : ℕ} (hm : m ≤ d) {r : ℝ} (hr : 0 ≤ r) (ht : x.val N ≤ r) :
    |x.moment (d+1) - power x.val N (d+1)| ≤ r ^ m := by
  have h₀ (i : ℕ) := x.nonnegative i
  have hsum : Summable (fun i => x.val i ^ (d+1)) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h₀ i) _) (fun i => by
      simpa only [pow_one] using pow_le_pow_of_le_one (h₀ i) (x.mem i).2
        (by omega : 1 ≤ d+1)) x.unit.summable
  unfold moment power
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun i => pow_nonneg (h₀ _) _)]
  calc
    _ ≤ ∑' i, x.val i * r ^ m := by
      apply Summable.tsum_le_tsum _ ((summable_nat_add_iff N).mpr hsum)
        (x.unit.summable.mul_right _)
      intro i
      rw [pow_succ, mul_comm (x.val i)]
      apply mul_le_mul _ (x.sorted (by omega : i ≤ i+N)) (h₀ _) (pow_nonneg hr m)
      exact (pow_le_pow_of_le_one (h₀ _) (x.mem _).2 hm).trans
        (pow_le_pow_left₀ (h₀ _) ((x.sorted (Nat.le_add_left N i)).trans ht) m)
    _ = _ := by rw [tsum_mul_right, x.unit.tsum_eq, one_mul]

/-- A bound for the ordered eigenvalues using traces alone. For any lower
threshold u on the larger entry, take n with 1/(n+2) ≤ r < u/2.
The tail contribution after division by (u/2)^m then decays geometrically. -/
theorem compare {n m : ℕ} {ε r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r)
    (ht : 1 ≤ ((n : ℝ) + 2) * r)
    (h : ∀ j ≤ n, |x.moment (m+j+1) - y.moment (m+j+1)| ≤ ε)
    {i : ℕ} (hi : i ≤ n) :
    (|x.val i - y.val i| / 4) ^ (n+1) * (max (x.val i) (y.val i) / 2) ^ m ≤
      2 ^ n * (ε + 2 * r ^ m) := by
  have htail (z : Spectrum) : z.val (n+1) ≤ r := by
    have hu := z.sorted_bound (n+1)
    push_cast at hu
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 2)
    linarith
  refine prefix_bound x.sorted y.sorted x.mem y.mem (by positivity) ?_ hi
  intro j hj
  have hh (z : Spectrum) := z.truncation (Nat.le_add_right m j) hr (htail z)
  have h₁ := abs_sub_le_iff.mp (hh x)
  have h₂ := abs_sub_le_iff.mp (hh y)
  have h₃ := abs_sub_le_iff.mp (h j hj)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Spectrum
end Mettapedia.Analysis.SpectrumMoments
