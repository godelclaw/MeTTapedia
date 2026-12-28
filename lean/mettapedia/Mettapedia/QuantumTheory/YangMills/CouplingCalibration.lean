import Mettapedia.QuantumTheory.YangMills.CouplingStability

/-!
# Calibration of a neutral coupling by one terminal observation

Two evolutions share a scalar difference x across all spatial volumes.
The stable differences S on the calibration box and R on a test box
may be unrelated. A backward estimate on x uses only S. A forward
estimate on their maximum then allows the test experiment to stop
before the calibration experiment. The bounds include an error in the
terminal reading and give the amplification of that error explicitly.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift.Calibration

variable {x S R : ℕ → ℝ} {ν B q δ d r ε : ℝ} {N n : ℕ}

/-- The excess over the cone grows by at least d in one step, even
when x itself need not grow. -/
theorem backward_step {s x s' x' : ℝ}
    (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hd : d = 1 - ν - δ * B) (hmargin : ν + δ * q ≤ δ * d)
    (hx : x ≤ x' + ν * (s + x)) (hstep : s' ≤ q * s + B * x) :
    d * (x - δ * s) ≤ x' - δ * s' := by
  subst d
  linarith only [hx, mul_le_mul_of_nonneg_left hstep hδ,
    mul_le_mul_of_nonneg_right hmargin hs]

theorem backward (hδ : 0 ≤ δ)
    (hd : d = 1 - ν - δ * B) (hd0 : 0 < d) (hmargin : ν + δ * q ≤ δ * d)
    (hs : ∀ i < N, 0 ≤ S i)
    (hx : ∀ i < N, x i ≤ x (i+1) + ν * (S i + x i))
    (hstep : ∀ i < N, S (i+1) ≤ q * S i + B * x i)
    (hend : x N ≤ δ * S N + ε) (hn : n ≤ N) :
    x n ≤ δ * S n + ε / d ^ (N-n) := by
  suffices hh : d ^ (N-n) * (x n - δ * S n) ≤ ε by
    rw [mul_comm] at hh
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ (pow_pos hd0 _)).mpr hh)
  induction N, hn using Nat.le_induction generalizing ε with
  | base => simpa using (show x n - δ * S n ≤ ε by linarith)
  | succ k h ih =>
    have ht := Nat.lt_succ_self k
    have hu := backward_step (hs k ht) hδ hd hmargin (hx k ht) (hstep k ht)
    rw [Nat.succ_sub h, pow_succ, mul_assoc]
    -- Compose the earlier segment with the last step at the actual endpoint.
    have hi : d ^ (k-n) * (x n - δ * S n) ≤ x k - δ * S k := by
      exact ih (fun i hl => hs i (Nat.lt_succ_of_lt hl))
        (fun i hl => hx i (Nat.lt_succ_of_lt hl))
        (fun i hl => hstep i (Nat.lt_succ_of_lt hl)) (by linarith)
    rw [← mul_assoc, mul_comm _ d, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi hd0.le).trans (hu.trans (by linarith))

private lemma forward {M : ℕ → ℝ} (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrd : r < d) (he : 0 ≤ ε)
    (hn : n ≤ N)
    (hstep : ∀ i < n, M (i+1) ≤ r * M i + B * (ε / d ^ (N-i))) :
    M n ≤ r ^ n * M 0 + B / (d-r) * (ε / d ^ (N-n)) := by
  have hd0 := lt_of_le_of_lt hr hrd
  have hdr := sub_pos.mpr hrd
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hn) (fun i hl => hstep i (Nat.lt_succ_of_lt hl))
    have ha : ε / d ^ (N-(k+1)) = d * (ε / d ^ (N-k)) := by
      rw [show N-k = N-(k+1)+1 by omega, pow_succ]
      field_simp
    calc
      _ ≤ _ := hstep k (Nat.lt_succ_self k)
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hh hr) _
      _ = _ := by
        rw [ha, pow_succ]
        field_simp
        ring

/-- A terminal calibration with tolerance ε controls the shared scalar
and the stable coordinate on a second box after any shorter evolution. -/
theorem calibrated (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hd : d = 1 - ν - δ * B) (hr : r = q + δ * B)
    (hrd : r < d) (hmargin : ν + δ * q ≤ δ * d) (he : 0 ≤ ε)
    (hs : ∀ i < N, 0 ≤ S i)
    (hx : ∀ i < N, x i ≤ x (i+1) + ν * (S i + x i))
    (hstep : ∀ i < N, S (i+1) ≤ q * S i + B * x i)
    (hend : x N ≤ δ * S N + ε) (hn : n ≤ N)
    (htest : ∀ i < n, R (i+1) ≤ q * R i + B * x i) :
    x n ≤ δ * S n + ε / d ^ (N-n) ∧
    max (S n) (R n) ≤ r ^ n * max (S 0) (R 0) + B / (d-r) * (ε / d ^ (N-n)) := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hb {j : ℕ} := backward (n := j) hδ hd (hr0.trans_lt hrd) hmargin hs hx hstep hend
  refine ⟨hb hn, forward (M := fun i => max (S i) (R i)) hB hr0 hrd he hn ?_⟩
  intro i hi
  have hi' := hi.trans_le hn
  have hm := mul_le_mul_of_nonneg_left (le_max_left (S i) (R i)) hδ
  have hb' := mul_le_mul_of_nonneg_left
    ((hb hi'.le).trans (add_le_add_left hm _)) hB
  simp only [hr, add_mul, add_assoc, mul_assoc]
  refine max_le ?_ ?_
  · linarith only [hstep i hi', hb',
      mul_le_mul_of_nonneg_left (le_max_left (S i) (R i)) hq]
  · linarith only [htest i hi, hb',
      mul_le_mul_of_nonneg_left (le_max_right (S i) (R i)) hq]

/-- At exact agreement neither the tested volume nor the distance to
the final reading enters the decay factor. -/
theorem exact_matching (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hd : d = 1 - ν - δ * B) (hr : r = q + δ * B)
    (hrd : r < d) (hmargin : ν + δ * q ≤ δ * d)
    (hs : ∀ i < N, 0 ≤ S i)
    (hx : ∀ i < N, x i ≤ x (i+1) + ν * (S i + x i))
    (hstep : ∀ i < N, S (i+1) ≤ q * S i + B * x i)
    (hend : x N ≤ δ * S N) (hn : n ≤ N)
    (htest : ∀ i < n, R (i+1) ≤ q * R i + B * x i) :
    x n ≤ δ * S n ∧ max (S n) (R n) ≤ r ^ n * max (S 0) (R 0) := by
  simpa using calibrated hδ hB hq hd hr hrd hmargin (le_refl 0) hs hx hstep
    (by simpa using hend) hn htest

end Mettapedia.QuantumTheory.YangMills.CouplingDrift.Calibration
