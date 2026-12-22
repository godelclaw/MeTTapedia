import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rigidity of atomic Fourier sums

A summable positive superposition of circle characters with first differences
tending to zero is supported on the trivial character. It suffices to observe
the real part. We use simultaneous recurrence on the countable product torus.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.AtomicCharacter

open Filter Topology

variable {ι : Type*} [Countable ι]

/-- There are arbitrarily late powers bringing every fixed coordinate back to one
in the limit, without any separation assumption on the frequencies. -/
theorem recurrent (z : ι → Circle) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
        ∀ i, Tendsto (fun n => z i ^ r n) atTop (𝓝 1) := by
  obtain ⟨v, φ, hφ, h⟩ :=
    CompactSpace.tendsto_subseq (fun n : ℕ => fun i => z i ^ n)
  have he (n) : n ≤ φ n := hφ.id_le n
  let ψ := fun n => φ n + n
  have hp : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  have hg (n) : φ n + n ≤ φ (ψ n) := he (ψ n)
  refine ⟨fun n => φ (ψ n) - φ n, tendsto_atTop_mono ?_ tendsto_id, ?_⟩
  · intro n
    exact Nat.le_sub_of_add_le' (hg n)
  intro i
  have hi : Tendsto (fun n => z i ^ φ n) atTop (𝓝 (v i)) :=
    tendsto_pi_nhds.mp h i
  have hpw (n) := pow_sub (z i) ((Nat.le_add_right (φ n) n).trans (hg n))
  simp_rw [hpw]
  simpa only [Function.comp_def, mul_inv_cancel] using
    (hi.comp hp).mul hi.inv

variable (w : ι → ℝ) (z : ι → Circle)

/-- Real part of an atomic Fourier sum at integer argument. -/
def cosineSum (p : ℕ) : ℝ := ∑' i, w i * ((z i : ℂ) ^ p).re

theorem recurrent_sum (hw : Summable w) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ p : ℕ, Tendsto (fun n => cosineSum w z (r n + p)) atTop
        (𝓝 (cosineSum w z p)) := by
  obtain ⟨r, hr, hz⟩ := recurrent z
  refine ⟨r, hr, fun p => ?_⟩
  unfold cosineSum
  refine tendsto_tsum_of_dominated_convergence (f := fun n i => w i * ((z i : ℂ) ^ (r n + p)).re)
    hw.abs (fun i => ?_) ?_
  · have hi : Tendsto (fun n => ((z i ^ r n : Circle) : ℂ)) atTop (𝓝 (↑(1 : Circle) : ℂ)) :=
      (continuous_subtype_val.tendsto _).comp (hz i)
    simp only [Circle.coe_pow, Circle.coe_one] at hi
    simp only [pow_add]
    have hm := (Complex.continuous_re.tendsto _).comp (hi.mul_const ((z i : ℂ) ^ p))
    simpa only [one_mul, Function.comp_def] using hm.const_mul (w i)
  · filter_upwards with n i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (Complex.abs_re_le_norm _).trans (by rw [norm_pow, Circle.norm_coe, one_pow])

theorem supported_at_one (hw : Summable w) (hp : ∀ i, 0 ≤ w i)
    (h : Tendsto (fun p => cosineSum w z (p+1) - cosineSum w z p) atTop (𝓝 0)) :
    ∀ i, 0 < w i → z i = 1 := by
  obtain ⟨r, hr, hz⟩ := recurrent_sum w z hw
  have h0 := hz 0
  simp only [Nat.add_zero] at h0
  have heq := tendsto_nhds_unique ((hz 1).sub h0) (h.comp hr)
  have hs : Summable (fun i => w i * (z i : ℂ).re) :=
    hw.abs.of_norm_bounded fun i => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <|
        (Complex.abs_re_le_norm _).trans (Circle.norm_coe (z i)).le
  have hn (i) : 0 ≤ w i - w i * (z i : ℂ).re :=
    sub_nonneg.mpr (mul_le_of_le_one_right (hp i)
      ((Complex.re_le_norm _).trans (Circle.norm_coe _).le))
  have he : ∑' i, (w i - w i * (z i : ℂ).re) = 0 := by
    rw [hw.tsum_sub hs]
    simpa [cosineSum] using (sub_eq_zero.mpr (sub_eq_zero.mp heq).symm)
  intro i hwi
  have hi := (hw.sub hs).le_tsum i (fun j _ => hn j)
  change w i - w i * (z i : ℂ).re ≤ ∑' j, (w j - w j * (z j : ℂ).re) at hi
  rw [he] at hi
  have hre : (z i : ℂ).re = 1 := by
    apply mul_left_cancel₀ hwi.ne'
    rw [mul_one]
    exact (sub_eq_zero.mp (le_antisymm hi (hn i))).symm
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  change ‖(z i : ℂ)‖ ^ 2 + Complex.normSq 1 - 2 * ((z i : ℂ) * (starRingEnd ℂ) 1).re = 0
  rw [Circle.norm_coe]
  norm_num [hre]

omit [Countable ι] in
theorem tendsto_sum {b : ι → ℝ} (hb : Summable b)
    {v : ℕ → ι → ℝ} {a : ℕ → ι → Circle} (hv : ∀ n i, ‖v n i‖ ≤ b i)
    (hw : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (ha : Tendsto a atTop (𝓝 z)) (p : ℕ) :
    Tendsto (fun n => cosineSum (v n) (a n) p) atTop (𝓝 (cosineSum w z p)) := by
  unfold cosineSum
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n i => v n i * ((a n i : ℂ) ^ p).re) hb (fun i => ?_) ?_
  · have hi : Tendsto (fun n => (a n i : ℂ)) atTop (𝓝 (z i : ℂ)) :=
      (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ha i)
    exact (hw i).mul ((Complex.continuous_re.tendsto _).comp (hi.pow p))
  · filter_upwards with n i
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((Complex.abs_re_le_norm _).trans (by rw [norm_pow, Circle.norm_coe, one_pow]))).trans
      (hv n i)

/-- The cutoff may depend on the integer being sampled. Only after passing
to the limit for each sample do we require consecutive differences to decay. -/
theorem tendsto_trivial {b : ι → ℝ} (hb : Summable b)
    {v : ℕ → ι → ℝ} {a : ℕ → ι → Circle} (hv : ∀ n i, ‖v n i‖ ≤ b i)
    (hw : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (hp : ∀ i, 0 < w i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in atTop, ∀ᶠ n in atTop,
      |cosineSum (v n) (a n) (p+1) - cosineSum (v n) (a n) p| ≤ ε) :
    Tendsto a atTop (𝓝 (fun _ => 1)) := by
  have hs : Summable w := hb.of_norm_bounded fun i =>
    le_of_tendsto (hw i).norm (Eventually.of_forall fun n => hv n i)
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨u, m, hm, hu⟩ := CompactSpace.tendsto_subseq (a ∘ ns)
  have he := hn.comp hm.tendsto_atTop
  have ht (p : ℕ) := tendsto_sum w u hb (v := v ∘ ns ∘ m)
    (fun n i => hv _ i) (fun i => (hw i).comp he) hu p
  have hd : Tendsto (fun p => cosineSum w u (p+1) - cosineSum w u p) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h (ε/2) (half_pos hε)] with p h₁
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (le_of_tendsto ((ht (p+1)).sub (ht p)).abs (he.eventually h₁))
      (half_lt_self hε)
  have h1 : u = fun _ => 1 := funext fun i =>
    supported_at_one w u hs (fun j => (hp j).le) hd i (hp i)
  rw [h1] at hu
  exact ⟨m, hu⟩

open Real in
/-- A compatible system on successively finer cyclic grids with phases
tending to one comes from a single integer character of the circle. -/
theorem integer_character {M : ℕ → ℕ} (hM : ∀ n, 0 < M n) {d : ℕ}
    (hm : ∀ n, M (n+1) = M n * d)
    {a : ℕ → Circle} (hp : ∀ n, a n ^ M n = 1) (ha : ∀ n, a (n+1) ^ d = a n)
    (ht : Tendsto a atTop (𝓝 1)) :
    ∃ k : ℤ, ∀ n, a n = Circle.exp ((k : ℝ) * (2 * π) / M n) := by
  let θ (n : ℕ) := Complex.arg (a n)
  have ht' : Tendsto θ atTop (𝓝 0) := by
    have hc : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (continuous_subtype_val.tendsto _).comp ht
    simpa [θ, Function.comp_def] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hc
  have ht'' : Tendsto (fun n => (d : ℝ) * θ (n+1)) atTop (𝓝 0) := by
    simpa using (ht'.comp (tendsto_add_atTop_nat 1)).const_mul (d : ℝ)
  have hθ : ∀ᶠ n in atTop, (d : ℝ) * θ (n+1) = θ n := by
    filter_upwards [ht''.eventually (Ioo_mem_nhds (neg_neg_of_pos pi_pos) pi_pos)] with n hn
    have he := Circle.arg_exp hn.1 hn.2.le
    rw [Circle.exp_natCast_mul, show Circle.exp (θ (n+1)) = a (n+1) from Circle.exp_arg _,
      ha n] at he
    exact he.symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hθ
  have hper : Circle.exp (M N * θ N) = 1 := by
    rw [Circle.exp_natCast_mul, show Circle.exp (θ N) = a N from Circle.exp_arg _, hp]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hper
  have hl (n : ℕ) (hn : N ≤ n) : M n * θ n = (k : ℝ) * (2 * π) := by
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ n hn ih => rw [hm, Nat.cast_mul, mul_assoc, hN n hn, ih]
  let P (n : ℕ) := a n = Circle.exp ((k : ℝ) * (2 * π) / M n)
  have hP (n : ℕ) (hn : N ≤ n) : P n := by
    have hn' : (M n : ℝ) ≠ 0 := by exact_mod_cast (hM n).ne'
    unfold P
    rw [← hl n hn, mul_div_cancel_left₀ _ hn']
    exact (Circle.exp_arg _).symm
  have back (n : ℕ) (h : P (n+1)) : P n := by
    have hd : 0 < d := Nat.pos_of_mul_pos_left (hm n ▸ hM (n+1))
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold P at h ⊢
    rw [← ha n, h, ← Circle.exp_natCast_mul, hm, Nat.cast_mul,
      ← div_div, mul_div_cancel₀ _ hd']
  refine ⟨k, fun n => ?_⟩
  rcases le_total N n with h|h
  · exact hP n h
  · exact Nat.decreasingInduction (fun i _ ih => back i ih) (hP N le_rfl) h

end Mettapedia.Analysis.AtomicCharacter
