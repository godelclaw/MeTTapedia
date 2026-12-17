import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Comparing probabilities by a bounded holomorphic interpolation

The endpoint weights may be chosen afresh for each pair of indices.
Only the two real integrals must be bounded below. In particular there
is no hypothesis on zeros of the partition function on the growing disk.
A common extensive change in log weights cancels from the comparison
of two boxes.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Metric Filter Real

namespace Mettapedia.ProbabilityTheory.HolomorphicComparison

variable {Ω Γ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {f g : Ω → ℝ} {M R c δ : ℝ}

/-- Only pointwise analyticity of the density is needed. -/
def Linked (μ : Measure Ω) (c M R : ℝ) (f g : Ω → ℝ) : Prop :=
  Integrable f μ ∧ Integrable g μ ∧ c ≤ ∫ x, f x ∂μ ∧ c ≤ ∫ x, g x ∂μ ∧
    ∀ x, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ M) ∧ h 0 = f x ∧ h 1 = g x

theorem Linked.bounds (h : Linked μ c M R f g) (hr : 1 < R) (x : Ω) :
    |f x| ≤ M ∧ |f x - g x| ≤ 2*M/R := by
  obtain ⟨h, hd, hm, hf, hg⟩ := h.2.2.2.2 x
  have h₀ := hm 0 (mem_ball_self (zero_lt_one.trans hr))
  have h₁ : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hr
  have hb : Set.MapsTo h (ball 0 R) (closedBall (h 0) (2*M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm_sub]
    linarith [norm_sub_le (h z) (h 0), hm z hz]
  have hx := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hb h₁
  rw [dist_zero_right, norm_one, mul_one, dist_comm, dist_eq_norm_sub, hf, hg,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
  exact ⟨by simpa [hf] using h₀, hx⟩

private theorem log_bound {x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (h : |x - y| ≤ δ) : |log x - log y| ≤ δ / c := by
  have hδ := (abs_nonneg _).trans h
  have step (x y : ℝ) (hx : c ≤ x) (hy : c ≤ y) (h : x-y ≤ δ) :
      log x - log y ≤ δ/c := by
    have hu := hc.trans_le hx
    have hv := hc.trans_le hy
    calc
      _ = log (x/y) := (log_div hu.ne' hv.ne').symm
      _ ≤ x/y - 1 := log_le_sub_one_of_pos (div_pos hu hv)
      _ = (x-y)/y := by rw [sub_div, div_self hv.ne']
      _ ≤ δ/y := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hδ hc hy
  exact abs_sub_le_iff.mpr ⟨step x y hx hy (abs_sub_le_iff.mp h).1,
    step y x hy hx (abs_sub_le_iff.mp h).2⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Linked.integral (h : Linked μ c M R f g) (hr : 1 < R) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ 2*M/R := by
  rw [← integral_sub h.1 h.2.1, ← Real.norm_eq_abs]
  have he : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ 2*M/R :=
    .of_forall fun x => by simpa using (h.bounds hr x).2
  simpa using norm_integral_le_of_norm_le_const he

theorem Linked.log_integral (h : Linked μ c M R f g) (hr : 1 < R) (hc : 0 < c) :
    |log (∫ x, f x ∂μ) - log (∫ x, g x ∂μ)| ≤ 2*M/R/c :=
  log_bound hc h.2.2.1 h.2.2.2.1 (h.integral hr)

private theorem div_bound {a b x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (h : |x - y| ≤ δ) (ha : |a| ≤ M) (hab : |a-b| ≤ δ) :
    |a/x-b/y| ≤ δ/c + M * δ / (c*c) := by
  have hu := hc.trans_le hx
  have hv := hc.trans_le hy
  rw [show a/x-b/y = (a-b)/y + a*(y-x)/(x*y) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_sub_comm y x, abs_of_pos hv, abs_of_pos (mul_pos hu hv)]
  have hm := (abs_nonneg _).trans ha
  have ht := (abs_nonneg _).trans h
  gcongr

theorem Linked.probability (h : Linked μ c M R f g) (hr : 1 < R) (hc : 0 < c)
    (x : Ω) :
    |f x / (∫ y, f y ∂μ) - g x / (∫ y, g y ∂μ)| ≤ (2*M/c + M * (2*M) / (c*c)) / R := by
  have hx := h.bounds hr x
  refine (div_bound hc h.2.2.1 h.2.2.2.1 (h.integral hr) hx.1 hx.2).trans ?_
  exact le_of_eq (by ring)

private theorem uniform_limit {A : Type*} (d : ℕ → A → ℝ) (K : ℝ)
    (h : ∀ R : ℝ, 1 < R → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x, |d i x - d j x| ≤ K/R) :
    ∃ d₀, TendstoUniformly d d₀ atTop := by
  have hc : UniformCauchySeqOn d atTop Set.univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr ?_
    intro ε he
    obtain ⟨R, hR⟩ := exists_gt (max 1 (K/ε))
    have hr := (le_max_left _ _).trans_lt hR
    have hl := (div_lt_iff₀ (zero_lt_one.trans hr)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hR))
    obtain ⟨N, hn⟩ := h R hr
    exact ⟨N, fun i hi j hj x _ => by rw [Real.dist_eq]; exact (hn i hi j hj x).trans_lt hl⟩
  have hp (x : A) : CauchySeq (fun n => d n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N, hn⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε he
    exact ⟨N, fun i hi j hj => hn i hi j hj x (Set.mem_univ _)⟩
  choose d₀ hd using fun x => cauchySeq_tendsto_of_complete (hp x)
  exact ⟨d₀, tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto fun x _ => hd x)⟩

/-- Two boxes, with volume ratio r and an arbitrary shift s in the second
log integral that induces a shift r s in the first. The interpolations need
not agree between different comparison pairs or different parameter values. -/
theorem two_box_limit (μ : Measure Ω) (ν : Measure Γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d : ℕ → S → Ω → ℝ) (p q : ℕ → S → ℝ) (r : ℝ) (hc : 0 < c)
    (h : ∀ R : ℝ, 1 < R → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ z : S,
      ∃ (f g : Ω → ℝ) (u v : Γ → ℝ) (s : ℝ),
        Linked μ c M R f g ∧ Linked ν c M R u v ∧
        (∀ x, d i z x = f x / (∫ y, f y ∂μ)) ∧ (∀ x, d j z x = g x / (∫ y, g y ∂μ)) ∧
        p i z - p j z = r * s + log (∫ x, f x ∂μ) - log (∫ x, g x ∂μ) ∧
        q i z - q j z = s + log (∫ x, u x ∂ν) - log (∫ x, v x ∂ν)) :
    (∃ d₀, TendstoUniformly (fun i (b : S × Ω) => d i b.1 b.2) d₀ atTop) ∧
    (∃ p₀, TendstoUniformly (fun i z => p i z - r * q i z) p₀ atTop) := by
  constructor
  · apply uniform_limit _ (2*M/c + M * (2*M) / (c*c))
    intro R hr
    obtain ⟨N, hn⟩ := h R hr
    refine ⟨N, ?_⟩
    intro i hi j hj b
    obtain ⟨f, g, u, v, s, h₁, -, hi', hj', -⟩ := hn i hi j hj b.1
    rw [hi', hj']
    exact h₁.probability hr hc b.2
  · apply uniform_limit _ ((1+|r|)*(2*M/c))
    intro R hr
    obtain ⟨N, hn⟩ := h R hr
    refine ⟨N, ?_⟩
    intro i hi j hj z
    obtain ⟨f, g, u, v, s, h₁, h₂, -, -, hp, hq⟩ := hn i hi j hj z
    rw [show p i z - r * q i z - (p j z - r * q j z) =
        (log (∫ x, f x ∂μ) - log (∫ x, g x ∂μ)) -
         r * (log (∫ x, u x ∂ν) - log (∫ x, v x ∂ν)) by
           linear_combination hp - r * hq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (h₁.log_integral hr hc)
      (mul_le_mul_of_nonneg_left (h₂.log_integral hr hc) (abs_nonneg r))).trans ?_
    exact le_of_eq (by ring)

end Mettapedia.ProbabilityTheory.HolomorphicComparison
