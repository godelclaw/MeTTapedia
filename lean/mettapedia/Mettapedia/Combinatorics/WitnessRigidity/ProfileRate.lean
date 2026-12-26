import Mettapedia.Combinatorics.WitnessRigidity.ProfileBlocks
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# An exponential separation between row count and rank

Every rate below (3/2)^(3/5) is achievable at every sufficiently
large size, at a balanced cut, simultaneously for every field.
The construction may depend on the target rate. We do not assert
that this rate is optimal.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Filter Topology
open scoped Classical

universe u

theorem condition_eventually {r : ℝ} (pos : 0 < r) (small : r < 1)
    (room : 8/9 < r^2) : ∀ᶠ m in atTop, Condition m r := by
  let c := (8/9 : ℝ) / r^2
  have hc : 0 ≤ c := by unfold c; positivity
  have lt : c < 1 := (div_lt_one (by positivity)).mpr room
  have lim : Tendsto (fun m : ℕ => 6 * ((m:ℝ) + 1) * c^m) atTop (𝓝 0) := by
    have h := ((tendsto_self_mul_const_pow_of_lt_one hc lt).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc lt)).const_mul (6:ℝ)
    simpa only [add_mul, one_mul, mul_assoc, add_zero, mul_zero] using h
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr small))] with m h
  unfold c at h
  change 6 * ((m:ℝ)+1) * (8/9 / r^2)^m < 1-r at h
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at h
  unfold Condition
  push_cast
  rw [pow_succ, pow_mul, pow_mul]
  have e : (8/9:ℝ) = 2 * (2/3:ℝ)^2 := by norm_num
  rw [e, mul_pow] at h
  exact le_of_eq_of_le (by ring) h.le

theorem parameters {q : ℝ} (below : q < (3/2)^6) :
    ∃ (r : ℝ) (m t : ℕ), 0 < r ∧ Condition m r ∧ 3^2 * factor t ^ 3 * q ≤ (3*r)^5 := by
  have close : ∀ᶠ r : ℝ in 𝓝[<] 1,
      0 < r ∧ 8/9 < r^2 ∧ 3^2 * (4/3)^3 * q < (3*r)^5 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have h : Tendsto (fun r : ℝ => r^2) (𝓝 1) (𝓝 (1^2)) := tendsto_id.pow 2
    have k : Tendsto (fun r : ℝ => (3*r)^5) (𝓝 1) (𝓝 ((3*1)^5)) :=
      (tendsto_id.const_mul (3:ℝ)).pow 5
    have h0 : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds zero_lt_one
    exact h0.and
      ((h.eventually (lt_mem_nhds (by norm_num))).and
      (k.eventually (lt_mem_nhds (by linarith))))
  obtain ⟨r, ⟨pos, room, bound⟩, small⟩ :=
    (close.and (show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin)).exists
  obtain ⟨m, hm⟩ := (condition_eventually pos small room).exists
  have lim : Tendsto factor atTop (𝓝 (4/3)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 4/5 by norm_num)
      (by norm_num)).const_mul 3).const_add (4/3)
    simpa only [mul_zero, add_zero] using! h
  obtain ⟨t, ht⟩ := ((((lim.pow 3).const_mul (3^2)).mul_const q).eventually
    (gt_mem_nhds bound)).exists
  exact ⟨r, m, t, pos, hm, le_of_lt ht⟩

theorem absorb {x q : ℝ} (hx : 1 ≤ x) (lt : x^10 < q) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ 5*(k*d) ≤ n/2 ∧ x^n ≤ q^(k*d) := by
  have pos : 0 < x := zero_lt_one.trans_le hx
  have high := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < q/(x^10) from (one_lt_div (by positivity)).mpr lt)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (high.eventually (eventually_ge_atTop (x^(10*d))))
  filter_upwards [eventually_ge_atTop ((b+1)*(10*d))] with n hn
  let k := n / (10*d)
  have size : k * (10*d) ≤ n := Nat.div_mul_le_self _ _
  have ge : b+1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 10*d)).mpr hn
  have kpos : 0 < k := by omega
  have kd : k ≤ k*d := Nat.le_mul_of_pos_right _ hd
  have eq : k*(10*d) = 10*(k*d) := by ring
  have up : n < k*(10*d) + 10*d := by
    have h := Nat.mod_add_div n (10*d)
    rw [Nat.mul_comm (10*d)] at h
    have := Nat.mod_lt n (by omega : 0 < 10*d)
    change n % (10*d) + k*(10*d) = n at h
    omega
  refine ⟨k, kpos, by omega, ?_⟩
  have h := hb (k*d) (by omega)
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, ← pow_add] at h
  exact (pow_le_pow_right₀ hx (by omega)).trans h

theorem separation {x : ℝ} (hx : 1 ≤ x) (lt : x^10 < (3/2)^6) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
      Fintype.card G.B = n - n/2 ∧ Enough.{u} G (x^n) := by
  obtain ⟨q, lq, uq⟩ := exists_between lt
  obtain ⟨r, m, t, pos, test, balance⟩ := parameters uq
  have hq : 0 ≤ q := (by positivity : 0 ≤ x^10).trans lq.le
  obtain ⟨d, hd, family⟩ := repeated.{u} pos test hq balance
  filter_upwards [absorb hx lq hd] with n hn
  obtain ⟨k, hk, size, cmp⟩ := hn
  obtain ⟨G, a, b, good⟩ := family k hk (n/2 - 5*(k*d)) (n - n/2 - 5*(k*d))
  refine ⟨G, by omega, by omega, ?_⟩
  intro K _
  exact ⟨(good K).1, (mul_le_mul_of_nonneg_left cmp (by positivity)).trans (good K).2⟩

theorem explicit_rate :
    ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
      Fintype.card G.B = n - n/2 ∧ Enough.{u} G ((127/100)^n) :=
  separation (by norm_num) (by norm_num)

end Mettapedia.Combinatorics.WitnessRigidity.Profile
