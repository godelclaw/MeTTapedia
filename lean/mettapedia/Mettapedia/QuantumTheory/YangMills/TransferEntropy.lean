import Mettapedia.QuantumTheory.YangMills.TransferDyadic

/-!
# Entropy variation under successive doublings

A nonnegative entropy can only decrease by spending its initial value
and subsequent increases. If later increases are bounded by a strict
fraction of this dissipation up to summable errors, both variations
are summable. After removal of the extensive term the same limit
holds for the logarithms of the absolute traces.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
open Finset (sum_range_succ)

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

namespace Entropy

variable {H D B : ℕ → ℝ} {q : ℝ} {l : ℕ}

/-- An arbitrary fixed delay and summable positive excess are allowed. -/
theorem absorb (hh : ∀ n, 0 ≤ H n) (hd : ∀ n, 0 ≤ D n)
    (hq : 0 ≤ q) (hq' : q < 1)
    (hs : Summable (fun n => max (D (n+l) - q * (H n + D n - H (n+1))) 0)) :
    Summable D := by
  let δ n := max (D (n+l) - q * (H n + D n - H (n+1))) 0
  have hp (n) : 0 ≤ δ n := le_max_right ..
  refine summable_of_sum_range_le (c := ((∑ i ∈ Finset.range l, D i) + q*H 0 +
    ∑' i, δ i) / (1-q)) hd ?_
  intro n
  have hu := Finset.sum_le_sum (s := Finset.range n) (f := fun i => D (l+i))
    (g := fun i => q * (D i - (H (i+1)-H i)) + δ i) (fun i _ => by
      have hi : D (i+l) - q * (H i + D i - H (i+1)) ≤ δ i := le_max_left ..
      rw [add_comm l i]
      linarith only [hi])
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_range_sub] at hu
  have hv := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left n l)) (f := D) (fun i _ _ => hd i)
  rw [Finset.sum_range_add] at hv
  rw [le_div_iff₀ (by linarith)]
  have he : ∑ i ∈ Finset.range n, δ i ≤ ∑' i, δ i :=
    Summable.sum_le_tsum (Finset.range n) (fun i _ => hp i) hs
  linarith only [hu,hv,he,mul_nonneg hq (hh n)]

theorem limit (hh : ∀ n, 0 ≤ H n) (hd : ∀ n, 0 ≤ D n)
    (hu : ∀ n, H (n+1) ≤ H n + D n) (hs : Summable D) :
    ∃ b : ℝ, Tendsto H atTop (𝓝 b) := by
  let F n := H n - ∑ i ∈ Finset.range n, D i
  have ha : Antitone F := by
    refine antitone_nat_of_succ_le fun n => ?_
    unfold F
    rw [sum_range_succ]
    linarith only [hu n]
  have hb : BddBelow (Set.range F) := by
    refine ⟨-(∑' i, D i),?_⟩
    rintro _ ⟨i,rfl⟩
    unfold F
    linarith only [hh i,hs.sum_le_tsum (Finset.range i) (fun j _ => hd j)]
  have ht := (tendsto_atTop_ciInf ha hb).add hs.hasSum.tendsto_sum_nat
  refine ⟨_,ht.congr fun n => ?_⟩
  exact sub_add_cancel ..

/-- Remove the homogeneous solution proportional to four-volume.
The forcing term only needs to have a limit. -/
theorem recover {b : ℝ}
    (hv : Tendsto (fun n => B n / 16^n) atTop (𝓝 0))
    (he : Tendsto (fun n => 16*B n - B (n+1)) atTop (𝓝 (15*b))) :
    Tendsto B atTop (𝓝 b) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 16)
  have hc : Tendsto (fun n => |B n-b| / 16^n) atTop (𝓝 0) := by
    have hh := hv.sub (tendsto_const_nhds (x := b) |>.div_atTop ht)
    simpa [← sub_div,abs_div] using hh.abs
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 he) ε hε)
  filter_upwards [eventually_ge_atTop m] with n hn
  let F j := (|B j-b|-ε/15)/16^j
  have hF : Tendsto F atTop (𝓝 0) := by
    have hh := hc.sub (tendsto_const_nhds (x := ε/15) |>.div_atTop ht)
    simpa [F,← sub_div] using hh
  have hn' : F n ≤ 0 := by
    apply ge_of_tendsto hF
    filter_upwards [eventually_ge_atTop n] with j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply ih.trans
      unfold F
      rw [pow_succ,← div_div, div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh := hm k (hn.trans hk)
      rw [Real.dist_eq, abs_lt] at hh
      rw [le_div_iff₀ (by norm_num)]
      rcases le_total b (B k) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hh.2,le_abs_self (B (k+1)-b)]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hh.1,neg_le_abs (B (k+1)-b)]
  have hb := (div_le_iff₀ (show (0:ℝ) < 16^n by positivity)).1 hn'
  rw [Real.dist_eq]
  linarith only [hb,hε]

end Entropy

/-- Order-two Rényi entropy in the spatial cube at inverse temperature x. -/
def cubeEntropy (Z : Boxes) (x : ℝ) :=
  2 * log (diagonal Z x) - log (Z (2*x) x x x)

/-- Positive variation from changing the three spatial periods in order.
The subsequent change in inverse temperature only decreases entropy. -/
def entropyRise (Z : Boxes) (x : ℝ) :=
  let a := log (diagonal Z x)
  let b := log (Z (2*x) x x x)
  let c := log (Z (2*x) (2*x) x x)
  let d := log (Z x (2*x) (2*x) (2*x))
  let e := log (diagonal Z (2*x))
  max (3*b-2*a-c) 0 + max (3*c-2*b-d) 0 + max (3*d-2*c-e) 0

namespace Law

variable {ι : Type*} {Z : Boxes} {E : Energy ι}
variable (h : Law Z E) {x : ℝ}
include h

theorem cubeEntropy_nonneg (hx : 0 < x) : 0 ≤ cubeEntropy Z x := by
  have ht := h.pos hx hx hx hx
  have ha := (h.cut x x x x hx hx hx hx).mul_left (Z x x x x)
  have hb := h.cut (2*x) x x x (by positivity) hx hx hx
  have hh : Z (2*x) x x x ≤ Z x x x x * Z x x x x := by
    refine hasSum_le ?_ hb ha
    intro i
    rw [show -(2*x) * E x x x i = -x * E x x x i + -x * E x x x i by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (h.term hx hx hx hx i) (exp_pos _).le
  have hv := log_le_log (h.pos (by positivity : 0 < 2*x) hx hx hx) hh
  rw [log_mul ht.ne' ht.ne'] at hv
  unfold cubeEntropy diagonal
  linarith only [hv]

theorem cubeEntropy_double (hx : 0 < x) :
    cubeEntropy Z (2*x) ≤ 2*log (Z x (2*x) (2*x) (2*x)) - log (diagonal Z (2*x)) := by
  have hx' : 0 < 2*x := by positivity
  have hh := (h.convex_log.cut _ _ _ hx' hx' hx').2 (show x ∈ Ioi (0:ℝ) from hx)
    (show 2*(2*x) ∈ Ioi (0:ℝ) from mul_pos (by norm_num : (0 : ℝ) < 2) hx')
    (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  simp only [smul_eq_mul, logBox, show 2/3*x+1/3*(2*(2*x))=2*x by ring] at hh
  unfold cubeEntropy diagonal
  linarith only [hh]

theorem cubeEntropy_bounds (hx : 0 < x) {d : ℝ} (hd : entropyRise Z x ≤ d) :
    cubeEntropy Z (2*x) ≤ cubeEntropy Z x + d ∧
    15*(cubeEntropy Z (2*x)-d) ≤ 16*log (diagonal Z x)-log (diagonal Z (2*x)) ∧
    16*log (diagonal Z x)-log (diagonal Z (2*x)) ≤ 15*(cubeEntropy Z x+d) ∧
    2*log (Z x (2*x) (2*x) (2*x)) - log (diagonal Z (2*x)) ≤ cubeEntropy Z x+d := by
  let a := log (diagonal Z x)
  let b := log (Z (2*x) x x x)
  let c := log (Z (2*x) (2*x) x x)
  let u := log (Z x (2*x) (2*x) (2*x))
  let e := log (diagonal Z (2*x))
  let r := 3*b-2*a-c
  let s := 3*c-2*b-u
  let t := 3*u-2*c-e
  change max r 0 + max s 0 + max t 0 ≤ d at hd
  have hr := le_max_left r 0
  have hs := le_max_left s 0
  have ht := le_max_left t 0
  have hr' := le_max_right r 0
  have hs' := le_max_right s 0
  have ht' := le_max_right t 0
  have h₃ : cubeEntropy Z (2*x) ≤ 2*u-e := h.cubeEntropy_double hx
  have he : cubeEntropy Z x = 2*a-b := rfl
  change _ ∧ _ ≤ 16*a-e ∧ 16*a-e ≤ _ ∧ 2*u-e ≤ _
  dsimp only [r,s,t] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hd,hr,hs,ht,hr',hs',ht',h₃,he]


/-- The nonnegative upper bounds on positive variation may be obtained
from separate two-axis comparisons. The bulk hypothesis uses only cubes. -/
theorem entropy_gap (hx : 0 < x)
    (hv : Tendsto (fun n : ℕ => log (diagonal Z (2^n*x)) / 16^n) atTop (𝓝 0))
    {D : ℕ → ℝ} (hd : ∀ n, entropyRise Z (2^n*x) ≤ D n) (hs : Summable D) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ A : Set ι, A.Finite ∧ A.ncard = N ∧
        (∀ i ∈ A, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ A, log 2 / (2*s) ≤ E t t t i) := by
  let y (n : ℕ) := 2^n*x
  let B (n : ℕ) := log (diagonal Z (y n))
  let H (n : ℕ) := cubeEntropy Z (y n)
  let V (n : ℕ) := log (Z (y n) (2*y n) (2*y n) (2*y n))
  have hy (n) : 0 < y n := by unfold y; positivity
  have hn (n) : 0 ≤ D n := (show 0 ≤ entropyRise Z (2^n*x) by
    unfold entropyRise; dsimp; positivity).trans (hd n)
  have he (n) : y (n+1) = 2*y n := by unfold y; ring
  have hu (n) : H (n+1) ≤ H n + D n ∧
      15*(H (n+1)-D n) ≤ 16*B n-B (n+1) ∧
      16*B n-B (n+1) ≤ 15*(H n+D n) ∧
      2*V n - B (n+1) ≤ H n + D n := by
    unfold H B V
    rw [he]
    exact h.cubeEntropy_bounds (hy n) (hd n)
  obtain ⟨b,hb⟩ := Entropy.limit (H := H) (fun n => h.cubeEntropy_nonneg (hy n)) hn
    (fun n => (hu n).1) hs
  have ha : Tendsto (fun n => H (n+1)) atTop (𝓝 b) := hb.comp (tendsto_add_atTop_nat 1)
  have hl := ha.sub hs.tendsto_atTop_zero
  have hr := hb.add hs.tendsto_atTop_zero
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have hB : Tendsto B atTop (𝓝 b) :=
    Entropy.recover hv (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hl.const_mul 15) (hr.const_mul 15) (fun n => (hu n).2.1) (fun n => (hu n).2.2.1))
  have hV : Tendsto (fun n => 2*V n - B (n+1)) atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha hr ?_ fun n => (hu n).2.2.2
    intro n
    change H (n+1) ≤ 2*V n - B (n+1)
    unfold H B V
    rw [he]
    exact h.cubeEntropy_double (hy n)
  refine h.dyadic_gap hx hB ?_ ?_
  · have hh := (hB.const_mul 2).sub hb
    rw [show 2*b-b=b by ring] at hh
    refine hh.congr fun n => ?_
    dsimp only [H,B,y,cubeEntropy]
    ring
  · have hh := (hV.add (hB.comp (tendsto_add_atTop_nat 1))).div_const 2
    rw [show (b+b)/2=b by ring] at hh
    refine hh.congr fun n => ?_
    change (2*V n - B (n+1) + B (n+1))/2 = V n
    ring

end Law

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
