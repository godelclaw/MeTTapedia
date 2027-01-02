import Mettapedia.QuantumTheory.YangMills.WilsonRegeneratedResponse

/-!
# Stationary source of a blocked plaquette

The low Fourier branch pays for the loss in the curl projection. This
gives a geometric covariance comparison on arbitrary test vectors. The
coefficient test below takes the analytic variation estimates as inputs,
including the two changes in the constrained minimizer. The last section
bounds the response to earlier fifth-order changes with arbitrary skips.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Filter
open scoped Topology Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonStationarySource

section Covariance

variable {ι : Type*}

private lemma product_loss (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    1 - ∑ i ∈ s, 4*p i*(1-p i) ≤ (∏ i ∈ s, p i)^3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,mul_pow]
    obtain ⟨hl,hu⟩ := hp i
    have hl' : 0 ≤ p i := by linarith
    have h : 1-4*p i*(1-p i) ≤ p i^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ 3*p i-1-p i^2 by nlinarith)]
    have ht : 0 ≤ ∑ j ∈ s, 4*p j*(1-p j) := by
      refine sum_nonneg fun j _ => ?_
      exact mul_nonneg (by linarith [(hp j).1]) (sub_nonneg.mpr (hp j).2)
    have h' : (p i)^3 ≤ 1 := pow_le_one₀ hl' hu
    linarith only [h, mul_le_mul_of_nonneg_left ih (pow_nonneg hl' 3),
      mul_nonneg ht (sub_nonneg.mpr h')]

/-- At the low preimage, t is the fine difference square, p = 1-t/4
and L is the coarse Laplacian. Discarding all other preimages suffices. -/
theorem low_branch [Fintype ι] (μ : ι) (t p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1)
    (ht : ∀ i, t i = 4*(1-p i)) {L : ℝ}
    (hL : L = ∑ i, 4*t i*p i) (hpos : 0 < L) :
    1/L ≤ (∏ i, p i)*p μ/(4*∑ i, t i) + 1/4 := by
  let P := ∏ i, p i
  have hn (i) : 0 ≤ p i := by linarith [(hp i).1]
  have ht0 (i) : 0 ≤ t i := by rw [ht]; linarith [(hp i).2]
  have hP : 0 ≤ P := prod_nonneg fun i _ => hn i
  have hpi (i) : P ≤ p i := by
    simpa using prod_le_prod_of_subset_of_le_one₀ (f:=p)
      (singleton_subset_iff.mpr (mem_univ i)) (fun j _ => hn j) (fun j _ _ => (hp j).2)
  have he : 4*(∑ i, t i)*P ≤ L := by
    rw [hL,mul_sum,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpi i) (mul_nonneg (by norm_num) (ht0 i))
  have hf : L ≤ 4*∑ i, t i := by
    rw [hL,mul_sum]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (mul_nonneg (by norm_num) (ht0 i)) (hp i).2
  have hl : 1-L/4 ≤ P^3 := by
    convert product_loss univ p hp using 2
    rw [hL,sum_div]
    exact sum_congr rfl fun i _ => by rw [ht]; ring
  have hb : (1-L/4) * (4*∑ i, t i) ≤ P*p μ * L := by
    calc
      _ ≤ P^3 * (4*∑ i, t i) := mul_le_mul_of_nonneg_right hl (hpos.le.trans hf)
      _ = P*P * (4*(∑ i, t i)*P) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hpi μ) hP) he
        (mul_nonneg (hpos.le.trans hf) hP) (mul_nonneg hP (hn μ))
  rw [← sub_le_iff_le_add,show 1/L-1/4=(1-L/4)/L by field_simp]
  exact (div_le_div_iff₀ hpos (hpos.trans_le hf)).mpr hb

/-- C is a sequence of quadratic forms on test vectors. B pulls a
test back one scale, d measures the squared norm of its codifferential.
The estimate compares any two depths using only the first increment. -/
theorem covariance_tail (C : ℕ → ι → ℝ) (B : ι → ι) (d : ι → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hb : ∀ x, d (B x) ≤ d x/4)
    (hc : ∀ k x, C (k+1) x = C k (B x) + d x/4)
    (h₀ : ∀ x, C 0 (B x) ≤ C 0 x) (h₁ : ∀ x, C 0 x ≤ C 1 x)
    (m r : ℕ) (x : ι) :
    C (m+r) x - C m x ∈ Set.Icc 0 (d x / 3 * (1/4:ℝ)^m) := by
  induction m generalizing x with
  | zero =>
    simp only [zero_add,pow_zero,mul_one]
    induction r generalizing x with
    | zero => simp; linarith [hd x]
    | succ r ih =>
      have h := ih (B x)
      have h1 := h₁ x
      rw [hc 0] at h1
      rw [hc]
      exact ⟨by linarith [h.1],by linarith [h.2,hb x,h₀ x]⟩
  | succ m ih =>
    rw [Nat.succ_add,hc,hc m,add_sub_add_right_eq_sub,pow_succ]
    have h := ih (B x)
    have ha := mul_le_mul_of_nonneg_right (hb x) (by positivity : 0 ≤ (1/4:ℝ)^m)
    exact ⟨h.1,h.2.trans (by linarith only [ha])⟩

end Covariance

open WilsonBulkResponse

/-- Project the quartic gradient off the pin. The factor 4 comes from
homogeneity, and the squared norm of the pin vector is ν. -/
theorem remove_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G g : E) {ν b : ℝ} (hν : ‖G‖^2 = ν) (he : inner ℝ G g = 4*ν*b) :
    ‖g - (4*b) • G‖^2 = ‖g‖^2 - 16*ν*b^2 := by
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hν,
      real_inner_comm,real_inner_smul_left,he]
  ring

/-- Lower bound with both minimizing shifts. Here v,u are their norms,
and the absolute derivative bounds already include Taylor factorials.
The strip and heat estimates providing these inputs are separate. -/
theorem stationary_floor {ν b c d e v u : ℝ}
    (hν : ν ∈ Set.Icc (1.386:ℝ) 1.3945)
    (hb : b ∈ Set.Icc (-0.000937:ℝ) (-0.000596))
    (hv : 0 ≤ v) (hv2 : v^2 ≤ 0.009414^2 - 16*ν*b^2)
    (hu : 0 ≤ u) (hu1 : u ≤ 0.000073+0.261*v)
    (hc : -0.0000035 - v^2/2 ≤ c)
    (hd : -(0.0000000083 + 0.000073*v + 0.261*v^2/2) ≤ d)
    (he : -(0.0000000001 + 0.00000022*v + 0.000638*v^2 + 3.183*v^3 + u^2/2) ≤ e) :
    0.00311 < jet (1/ν) b c d e 4 := by
  have hn : 0 < ν := by linarith [hν.1]
  have hb2 : 0.000596^2 ≤ b^2 := by nlinarith [hb.2]
  have ht := mul_le_mul hν.1 hb2 (by norm_num) hn.le
  have hv' : v ≤ 0.009 := by nlinarith only [hv2,ht]
  have hu' : u ≤ 0.002422 := by linarith only [hu1,hv']
  have hv₂ := pow_le_pow_left₀ hv hv' 2
  have hv₃ := pow_le_pow_left₀ hv hv' 3
  have hu₂ := pow_le_pow_left₀ hu hu' 2
  have ha := one_div_le_one_div_of_le hn hν.2
  change 0.00311 < 8*(1/ν)/1575+164*b/945+26*c/15+32*d/3+32*e
  linarith only [ha,hb.1,hc,hd,he,hv',hv₂,hv₃,hu₂]

/-- At each fixed depth the volume tail can start arbitrarily late.
A positive floor on the limiting prices rules out a homogeneous
contraction even allowing quadratic errors and a vanishing source.
All prices and errors have been divided by the common thermal scale. -/
theorem no_vanishing_source {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ℕ → ι → ℝ) (s : ι → ℝ) (ε : ℕ → ι → ℝ) (p : ℕ → ℝ)
    (ha : ∀ j, Tendsto (a j) l (𝓝 (p j))) (hs : Tendsto s l (𝓝 0))
    (he : ∀ j, Tendsto (ε j) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hp : ∀ j, δ ≤ p j)
    {q : ℝ} (hq : q ∈ Set.Ico (0:ℝ) 1) (C : ℝ) :
    ¬ ∀ j, ∀ᶠ i in l, a (j+1) i ≤ q*a j i + C*s i*(a j i)^2 + ε j i := by
  intro h
  have step (j : ℕ) : p (j+1) ≤ q*p j := by
    have H := (((ha j).const_mul q).add ((hs.const_mul C).mul ((ha j).pow 2))).add (he j)
    simpa using le_of_tendsto_of_tendsto (ha (j+1)) H (h j)
  have hg (j : ℕ) : p j ≤ q^j*p 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (step j).trans (mul_le_mul_of_nonneg_left ih hq.1)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const (p 0)
  have ho : δ ≤ 0 * p 0 :=
    ge_of_tendsto ht (Eventually.of_forall fun j => (hp j).trans (hg j))
  exact hδ.not_ge (by simpa using ho)

section Transport

/-- A direct response may skip intermediate scales. For k+1 doublings
the dyadic side is N and weights measure distance in output units. -/
theorem skipped_row {ι : Type*} (P : Finset ι) (w b : ι → ℝ)
    (k : ℕ) {N : ℝ} (hN : N = 2^(k+1))
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hb : ∀ i ∈ P, |b i| ≤ 5/(4*N^2))
    (hs : ∑ i ∈ P, (b i)^2 ≤ 3/2)
    (hm : ∑ i ∈ P, w i ^ 16 * (b i)^2 ≤ 100) :
    ∑ i ∈ P, w i * b i ^ 10 ≤ 24/65536*(1/65536:ℝ)^k := by
  have hh : ∑ i ∈ P, w i * b i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ P, (2 * b i ^ 2 + w i ^ 16 * b i ^ 2 / 32768) := by
        apply sum_le_sum
        intro i hi
        by_cases hiw : w i ≤ 2
        · exact (mul_le_mul_of_nonneg_right hiw (sq_nonneg _)).trans
            (le_add_of_nonneg_right (by positivity))
        have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (le_of_not_ge hiw) 15
        have h : 32768*w i ≤ w i^16 := by
          rw [show 16=15+1 from rfl, pow_succ]
          exact mul_le_mul_of_nonneg_right (by norm_num at hh; exact hh) (hw i hi)
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (b i)),sq_nonneg (b i)]
      _ ≤ _ := by rw [sum_add_distrib,← sum_div,← mul_sum]; linarith only [hs,hm]
  calc
    _ ≤ (5/(4*N^2))^8 * ∑ i ∈ P, w i * b i^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [show w i * b i^10 = |b i|^8 * (w i*b i^2) by
        rw [Even.pow_abs (by decide : Even 8)]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb i hi) _)
        (mul_nonneg (hw i hi) (sq_nonneg _))
    _ ≤ (5/(4*N^2))^8 * 4 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (5/4:ℝ)^8 * 4 * (1/65536)^(k+1) := by
      rw [hN,show (1/65536:ℝ)=(1/2)^16 by norm_num,← pow_mul (1/2:ℝ) 16,
        Nat.mul_comm 16, pow_mul (1/2:ℝ) (k+1)]
      simp only [one_div, inv_pow]
      ring
    _ ≤ _ := by rw [pow_succ (1/65536:ℝ) k]; linarith only [show (0:ℝ) ≤ (1/65536)^k by positivity]

/-- Sum all compositions of the direct rows. a/(a+b) of the geometric
majorant is available after the first step, uniformly in the last depth. -/
theorem history_majorant (u : ℕ → ℝ) {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : u 0 ≤ M) (h : ∀ n, u (n+1) ≤ ∑ i ∈ range (n+1), a*b^(n-i)*u i)
    (n : ℕ) : u (n+1) ≤ M*a*(a+b)^n := by
  let v (k : ℕ) := ∑ i ∈ range (k+1), a*b^(k-i)*u i
  suffices v n ≤ M*a*(a+b)^n from (h n).trans this
  induction n with
  | zero =>
    simp only [v,zero_add,sum_range_one,tsub_self,pow_zero,mul_one]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left h₀ ha
  | succ n ih =>
    have hv : v (n+1) = b*v n + a*u (n+1) := by
      unfold v
      rw [sum_range_succ,mul_sum,tsub_self,pow_zero,mul_one]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)),pow_succ]
      ring
    rw [hv]
    have hn : u (n+1) ≤ v n := h n
    linarith only [mul_le_mul_of_nonneg_left (hn.trans ih) ha,
      mul_le_mul_of_nonneg_left ih hb, pow_succ (a+b) n,
      show M*a*(a+b)^(n+1) = (a+b)*(M*a*(a+b)^n) by ring]

theorem centered_decay (u : ℕ → ℝ) {M : ℝ} (h₀ : u 0 ≤ M)
    (h : ∀ n, u (n+1) ≤ ∑ i ∈ range (n+1), 24/65536*(1/65536)^(n-i)*u i)
    (n : ℕ) : u (n+1) ≤ M*(24/65536)*(25/65536)^n := by
  convert history_majorant u (by norm_num : (0:ℝ) ≤ 24/65536)
    (by norm_num : (0:ℝ) ≤ 1/65536) h₀ h n using 2
  norm_num

end Transport

end Mettapedia.QuantumTheory.YangMills.WilsonStationarySource
