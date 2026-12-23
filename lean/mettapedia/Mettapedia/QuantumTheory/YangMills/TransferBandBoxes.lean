import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.QuantumTheory.YangMills.TransferBand

/-!
# Quadratic improvement for four-dimensional traces near an integer

A box and its larger comparisons stay in a common aspect range. Shorter
measurements need a slightly wider range. They enter only in the quadratic
error and are controlled by extending the three transverse periods.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

abbrev Boxes := ℝ → ℝ → ℝ → ℝ → ℝ

variable {F : Boxes} {N : ℕ} {s t δ ε : ℝ} {ι : Type*}

/-- The trace may have an absolute vacuum contribution. Only cyclic
symmetry and the transfer representation at multiples of a time are used. -/
structure Spectral (ι : Type*) (F : Boxes) : Prop where
  rotate : ∀ a b c d, F a b c d = F b c d a
  moments : ∀ t b c d, 0 < t → 0 < b → 0 < c → 0 < d →
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, 0 < k → HasSum (fun i => w i ^ k) (F (k*t) b c d)

/-- All four periods lie in a window with ratio sixteen. -/
def Close (F : Boxes) (N : ℕ) (s δ : ℝ) : Prop :=
  ∀ x, s ≤ x → ∀ a b c d,
    a ∈ Icc x (16*x) → b ∈ Icc x (16*x) → c ∈ Icc x (16*x) → d ∈ Icc x (16*x) →
    |F a b c d - N| ≤ δ

variable (h : Spectral ι F)
include h

private theorem extend_side {x a b c d : ℝ} (hx : 0 < x)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hδ : δ ≤ 1/100)
    (ha : a ∈ Icc x (32*x))
    (hf : ∀ u ∈ Icc x (16*x), |F u b c d - N| ≤ δ) :
    |F a b c d - N| ≤ 136*δ := by
  by_cases hm : a ≤ 16*x
  · have hh := hf a ⟨ha.1, hm⟩
    linarith only [hh, abs_nonneg (F a b c d - N)]
  obtain ⟨w, hw, hz⟩ := h.moments (a/8) b c d (by linarith) hb hc hd
  have hh (k : ℕ) (hk : k ∈ Icc 1 (4:ℕ)) :
      |F (k*(a/8)) b c d - N| ≤ δ := by
    have hu : (1:ℝ) ≤ k := by exact_mod_cast hk.1
    have hv : (k:ℝ) ≤ 4 := by exact_mod_cast hk.2
    exact hf _ ⟨by nlinarith [ha.1], by nlinarith [ha.1,ha.2]⟩
  have hp := advance hw hδ hz (hh 1 (by decide)) (hh 2 (by decide)) (hh 4 (by decide))
  norm_num at hp
  rwa [show 8*(a/8)=a by ring] at hp

private theorem half {b c d : ℝ} (ht : 0 < t) (hst : 2*s ≤ t)
    (hb : b ∈ Icc t (16*t)) (hc : c ∈ Icc t (16*t)) (hd : d ∈ Icc t (16*t))
    (hδ : 136^3*δ ≤ 1/100) (hu : Close F N s δ) :
    |F (t/2) b c d - N| ≤ 136^3 * δ := by
  have hx : 0 < t/2 := by positivity
  have hb' : 0 < b := ht.trans_le hb.1
  have hc' : 0 < c := ht.trans_le hc.1
  have hd' : 0 < d := ht.trans_le hd.1
  have shift : ∀ v ∈ Icc t (16*t), v ∈ Icc (t/2) (32*(t/2)) := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [h.rotate, show 136^3*δ = 136*(136*(136*δ)) by ring]
  refine extend_side h hx hc' hd' hx (by linarith) (shift _ hb) ?_
  intro u hu'
  rw [h.rotate]
  refine extend_side h hx hd' hx (hx.trans_le hu'.1) (by linarith) (shift _ hc) ?_
  intro v hv
  rw [h.rotate]
  refine extend_side h hx hx (hx.trans_le hu'.1) (hx.trans_le hv.1) (by linarith) (shift _ hd) ?_
  intro z hz
  exact hu (t/2) (by linarith) _ _ _ _ hz ⟨le_rfl,by linarith⟩ hu' hv


private theorem shortest {b c d : ℝ} (ht : 0 < t) (hst : 2*s ≤ t)
    (hb : b ∈ Icc t (16*t)) (hc : c ∈ Icc t (16*t)) (hd : d ∈ Icc t (16*t))
    (hδ : 136^3*δ ≤ 1/100) (hu : Close F N s δ) (hv : Close F N (2*s) ε) :
    |F t b c d - N| ≤ (171/256)*ε + 36864*(136^3*δ)^2 := by
  obtain ⟨w, hw, hz⟩ := h.moments (t/2) b c d (by positivity)
    (ht.trans_le hb.1) (ht.trans_le hc.1) (ht.trans_le hd.1)
  have he := hu t (by linarith) _ b c d ⟨le_rfl,by linarith⟩ hb hc hd
  have hδ' : δ ≤ 136^3 * δ := by linarith only [he, abs_nonneg (F t b c d - N)]
  have he' := hu t (by linarith) (2*t) b c d ⟨by linarith,by linarith⟩ hb hc hd
  have hl (k : ℕ) (hk : k ∈ Icc 2 (32:ℕ)) :
      |F (k*(t/2)) b c d - N| ≤ ε := by
    have hu' : (2:ℝ) ≤ k := by exact_mod_cast hk.1
    have hv' : (k:ℝ) ≤ 32 := by exact_mod_cast hk.2
    exact hv t hst _ _ _ _ ⟨by nlinarith,by nlinarith⟩ hb hc hd
  have help := backward hw hδ hz
    (by simpa using half h ht hst hb hc hd hδ hu)
    (by simp only [Nat.cast_ofNat]; rw [show 2*(t/2)=t by ring]; exact he.trans hδ')
    (by simp only [Nat.cast_ofNat]; rw [show 4*(t/2)=2*t by ring]; exact he'.trans hδ')
    (hl 4 (by decide)) (hl 16 (by decide)) (hl 32 (by decide))
  simp only [Nat.cast_ofNat] at help
  rwa [show 2*(t/2)=t by ring] at help

theorem improve (hs : 0 < s) (hδ : 136^3*δ ≤ 1/100)
    (hu : Close F N s δ) (hv : Close F N (2*s) ε) :
    Close F N (2*s) ((171/256)*ε + 36864*(136^3*δ)^2) := by
  intro x hx a b c d ha hb hc hd
  let y := min a (min b (min c d))
  have hl : x ≤ y := le_min ha.1 (le_min hb.1 (le_min hc.1 hd.1))
  have ht := (show 0 < 2*s by positivity).trans_le (hx.trans hl)
  have ha' : a ∈ Icc y (16*y) := ⟨min_le_left _ _,by linarith [ha.2]⟩
  have hb' : b ∈ Icc y (16*y) :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),by linarith [hb.2]⟩
  have hc' : c ∈ Icc y (16*y) :=
    ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),by linarith [hc.2]⟩
  have hd' : d ∈ Icc y (16*y) :=
    ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),by linarith [hd.2]⟩
  have H (r u v) (hr : r ∈ Icc y (16*y)) (hu' : u ∈ Icc y (16*y))
      (hv' : v ∈ Icc y (16*y)) :=
    shortest h ht (hx.trans hl) hr hu' hv' hδ hu hv
  have he : y = a ∨ y = b ∨ y = c ∨ y = d := by
    simp only [y,min_def]
    split_ifs <;> simp
  rcases he with e|e|e|e
  · rw [← e]; exact H _ _ _ hb' hc' hd'
  · rw [h.rotate,← e]; exact H _ _ _ hc' hd' ha'
  · rw [h.rotate, h.rotate,← e]; exact H _ _ _ hd' ha' hb'
  · rw [h.rotate, h.rotate, h.rotate,← e]; exact H _ _ _ ha' hb' hc'


/-- The hypothesis ranges over all larger comparable rectangles, so
the linear term can be eliminated at the new minimum length. -/
theorem quadratic (hs : 0 < s) (hδ : 136^3*δ ≤ 1/100)
    (hu : Close F N s δ) : Close F N (2*s) (10^18 * δ^2) := by
  have he : δ ≥ 0 := by
    have h₀ : s ∈ Icc s (16*s) := ⟨le_rfl,by linarith⟩
    exact (abs_nonneg _).trans (hu s le_rfl _ _ _ _ h₀ h₀ h₀ h₀)
  have hn (n : ℕ) : Close F N (2*s) (10^18*δ^2+(171/256)^n*δ) := by
    induction n with
    | zero =>
      intro x hx a b c d ha hb hc hd
      exact (hu x (by linarith) _ _ _ _ ha hb hc hd).trans
        (by rw [pow_zero, one_mul]; exact le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro x hx a b c d ha hb hc hd
      refine (improve h hs hδ hu ih x hx a b c d ha hb hc hd).trans ?_
      rw [pow_succ _ n]
      linarith only [sq_nonneg δ]
  intro x hx a b c d ha hb hc hd
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (171/256:ℝ) by norm_num)
    (by norm_num)).mul_const δ
  simpa using ge_of_tendsto' (ht.const_add (10^18*δ^2))
    (fun n => hn n x hx a b c d ha hb hc hd)

/-- Once a whole tail is close to an integer, its approach is at
least exponential in the shortest side. The threshold is independent
of both the index type and the integer. -/
theorem exponential (hs : 0 < s) (hu : Close F N s (1/(2*10^18))) (j : ℕ) :
    Close F N (2^j * s) ((1/2:ℝ)^(2^j : ℕ) / 10^18) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul, pow_zero, pow_one]
    convert! hu using 1
    ring
  | succ j ih =>
    have hδ : 136^3 * ((1/2:ℝ)^(2^j : ℕ) / 10^18) ≤ 1/100 := by
      have hh := pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 ≤ 1 by norm_num) (n := (2^j:ℕ))
      linarith only [hh]
    have hi := quadratic h (by positivity) hδ ih
    rw [show (2:ℝ)^(j+1)*s = 2*(2^j*s) by ring, pow_succ (2:ℕ), pow_mul]
    convert! hi using 1
    ring

omit h in
private lemma close_log {u : ℝ} (h : 1/2 ≤ u) : (log u)^2 ≤ 4 * cost u := by
  have hu : 0 < u := by linarith
  have hl := log_le_sub_one_of_pos hu
  have hl' := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv, inv_eq_one_div] at hl'
  have ha : |log u| ≤ 2*|u-1| := by
    refine abs_le'.mpr ⟨hl.trans (by linarith [le_abs_self (u-1), abs_nonneg (u-1)]), ?_⟩
    have hc : -log u + 1 ≤ 1/u := le_sub_iff_add_le.mp hl'
    have hm := (le_div_iff₀ hu).mp hc
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [hm,neg_le_abs (u-1),mul_le_mul_of_nonneg_right h (abs_nonneg (u-1))]
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, mul_pow, sq_abs] at he
  linarith only [he,(high h).1]

/-- At every large spatial cube the stated moments determine an isolated
band. Energies include the bulk subtraction. Outside the band the lower
bound uses only the length s in the uniform hypothesis. -/
theorem spectral_gap {κ : Type*} (hs : 0 < s) (hu : Close F N s (1/(2*10^18)))
    (ht : s ≤ t) (E : κ → ℝ)
    (hz : ∀ k : ℕ, 0 < k →
      HasSum (fun i => exp (-(k*t)*E i)) (F (k*t) t t t)) :
    ∃ B : Set κ, B.Finite ∧ B.ncard = N ∧
      (∀ i ∈ B, (t * E i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
      (∀ i ∉ B, log 2 / (2*s) ≤ E i) := by
  have ht0 := hs.trans_le ht
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hs).2 ht)
    (by norm_num : (1:ℝ) < 2)
  have he := exponential h hs hu j
  have hb (k : ℕ) (hk : k ∈ Icc 1 (4:ℕ)) :
      |F (k*t) t t t - N| ≤ (1/2:ℝ)^(2^j : ℕ) / 10^18 := by
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk.1
    have h₂ : (k:ℝ) ≤ 4 := by exact_mod_cast hk.2
    have h₃ : t ∈ Icc t (16*t) := ⟨le_rfl,by linarith⟩
    exact he t ((le_div_iff₀ hs).mp hj) _ _ _ _
      ⟨by nlinarith,by nlinarith⟩ h₃ h₃ h₃
  let w := fun i => exp (-t*E i)
  have hm (k : ℕ) (hk : 0 < k) : HasSum (fun i => w i ^ k) (F (k*t) t t t) := by
    refine (hz k hk).congr_fun ?_
    intro i
    unfold w
    rw [← exp_nat_mul]
    congr 1
    ring
  have hδ : (1/2:ℝ)^(2^j : ℕ) / 10^18 ≤ 1/100 := by
    linarith only [pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1 by norm_num) (n := (2^j:ℕ))]
  obtain ⟨hr, hd⟩ := rank (w := w) (fun _ => (exp_pos _).le) hδ hm
    (hb 1 (by decide)) (hb 2 (by decide)) (hb 4 (by decide))
  have hs' : Summable w := by simpa using (hm 1 (by decide)).summable
  have hu' : (1/2:ℝ)^(2^j : ℕ) ≤ exp (-(log 2 / (2*s))*t) := by
    rw [one_div, inv_pow, ← exp_log (by positivity : 0 < (2:ℝ)^(2^j:ℕ)), ← exp_neg,
      log_pow,exp_le_exp]
    push_cast
    rw [pow_succ] at hj'
    have hlog := log_pos (by norm_num : (1:ℝ) < 2)
    have hmul := (div_lt_iff₀ hs).mp hj'
    field_simp
    linarith
  refine ⟨upper w,upper_finite hs',hr,?_,?_⟩
  · intro i hi
    have hl := close_log (show 1/2 ≤ w i from hi)
    rw [show log (w i) = -t*E i by exact log_exp _] at hl
    linarith only [hl,hd i,hu',cost_nonneg (exp_pos (-t*E i)).le]
  · intro i hi
    have hl := low (show 0 ≤ w i from (exp_pos _).le) (lt_of_not_ge hi)
    have hh : w i ≤ exp (-(log 2 / (2*s))*t) := by
      linarith only [hl,hd i,hu',exp_pos (-t*E i)]
    exact le_of_mul_le_mul_left (by linarith only [exp_le_exp.mp hh]) ht0

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
