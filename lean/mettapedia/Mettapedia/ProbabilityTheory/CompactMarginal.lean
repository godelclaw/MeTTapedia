import Mettapedia.Analysis.JetPullback
import Mettapedia.ProbabilityTheory.LogConcave

/-!
# Finite derivatives of compact marginals

Partial differentiation through a compact integral controls each operator
norm by the integral of a majorant. For a composition with vanishing
quadratic response on a linear subspace, errors in the position and
differential of a random lift are charged in mean.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory ContinuousLinearMap

namespace Mettapedia.ProbabilityTheory.CompactMarginal

open LogConcave Mettapedia.Analysis

universe u

variable {E G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)]
  {K : Set T} {k n : ℕ}

private def partialX (f : E × T → G) (p : E × T) :=
  (fderiv ℝ f p).comp (inl ℝ E T)

omit [FiniteDimensional ℝ E] [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)] in
private lemma partialX_smooth {f : E × T → G} (hf : ContDiff ℝ (k+1 : ℕ) f) :
    ContDiff ℝ k (partialX f) := by
  exact (hf.fderiv_right (m := k) (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ E] [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)] in
private lemma partialX_eq {f : E × T → G} (hf : ContDiff ℝ 1 f) (t : T) :
    (fun x => partialX f (x,t)) = fderiv ℝ (fun x => f (x,t)) := by
  funext x
  have h : HasFDerivAt (fun y : E => (y,t)) (inl ℝ E T) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((hf.differentiable (by decide) (x,t)).hasFDerivAt.comp x h).fderiv.symm

private lemma fderiv_compact {f : E × T → G} (hf : ContDiff ℝ 1 f) (hK : IsCompact K) :
    fderiv ℝ (fun x => ∫ t in K, f (x,t)) = fun x => ∫ t in K, partialX f (x,t) :=
  funext fun x => (hasFDerivAt_integral_compact f hf x hK).fderiv

theorem smooth {f : E × T → G} (hf : ContDiff ℝ k f) (hK : IsCompact K) :
    ContDiff ℝ k (fun x => ∫ t in K, f (x,t)) := by
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_parametric_integral_of_continuous
      (f := fun x t => f (x,t)) hf.continuous hK
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_compact _ h1 x hK).differentiableAt, ?_, ?_⟩
    · simp
    · rw [fderiv_compact h1 hK]
      exact ih (partialX_smooth hf)

/-- The majorant need only hold at the chosen point. Joint regularity
and compactness justify all derivative interchanges. -/
theorem derivative_bound {f : E × T → G} {x : E} (hK : IsCompact K)
    (hf : ContDiff ℝ k f) {B : T → ℝ} (hB : IntegrableOn B K)
    (hb : ∀ t ∈ K, ‖iteratedFDeriv ℝ k (fun y => f (y,t)) x‖ ≤ B t) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ t in K, f (y,t)) x‖ ≤ ∫ t in K, B t := by
  induction k generalizing G with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact norm_integral_le_of_norm_le hB
      ((ae_restrict_mem hK.measurableSet).mono hb)
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_compact h1 hK]
    apply ih (partialX_smooth hf)
    intro t ht
    rw [partialX_eq h1, norm_iteratedFDeriv_fderiv]
    exact hb t ht

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jointly smooth lift of a field and an auxiliary random variable.
Only the integrated errors of the two lower orders occur on the right.
The restricted measure need not be normalized. -/
theorem pullback {f : F → G} {g : E × T → F} (A : E →L[ℝ] F)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) (hn : 3 ≤ n)
    (hK : IsCompact K) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    {C L : ℝ} (hc : 0 ≤ C) (hL : L ≤ 1) (ha : ‖A‖ ≤ L)
    {δ ε : T → ℝ} (hδ : IntegrableOn δ K) (hε : IntegrableOn ε K)
    (hd : ∀ t ∈ K, ‖g (0,t)‖ ≤ δ t)
    (he : ∀ t ∈ K, ‖fderiv ℝ (fun x => g (x,t)) 0 - A‖ ≤ ε t)
    (hb : ∀ t ∈ K, ∀ z ∈ segment ℝ (0:F) (g (0,t)), ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    (hf' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, i ≤ n →
      ‖iteratedFDeriv ℝ i f (g (z,t))‖ ≤ C)
    (hg' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x => g (x,t)) z‖ ≤ L^i)
    {z : E} (hz : z ∈ s) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (fun x => ∫ t in K, f (g (x,t))) z‖ ≤
      C * ((if k < 2 then 4 else 2*L^2) * (∫ t in K, δ t) + 2 * L * (∫ t in K, ε t) +
        volume.real K * n.factorial * L^3) := by
  let a := if k < 2 then (4:ℝ) else 2*L^2
  let B := fun t => C * (a*δ t + 2*L*ε t + n.factorial * L^3)
  have hc' : IntegrableOn (fun _t : T => (n.factorial:ℝ) * L^3) K :=
    integrableOn_const hK.measure_ne_top
  have hd' := hδ.const_mul a
  have he' := hε.const_mul (2*L)
  have hB : IntegrableOn B K := ((hd'.add he').add hc').const_mul C
  have hfg : ContDiff ℝ k (f ∘ g) := (hf.comp hg).of_le (by exact_mod_cast hk)
  refine (derivative_bound (x := z) hK hfg hB ?_).trans (le_of_eq ?_)
  · intro t ht
    have hg₁ : ContDiff ℝ n (fun x : E => g (x,t)) :=
      hg.comp (contDiff_id.prodMk contDiff_const)
    exact JetPullback.pullback A hs h0 hr hn hf hg₁ hf0 hf1 hf2 hc hL ha
      (hd t ht) (he t ht) (hb t ht) (hf' t ht) (hg' t ht) hz hk
  · unfold B
    rw [integral_const_mul, integral_add (f := fun t => a*δ t + 2*L*ε t) (hd'.add he') hc',
      integral_add hd' he',
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_assoc (volume.real K)]

/-- Cost after four-dimensional volume rescaling. The displacement need
only be small in mean in the fine norm. A differential error of order
one over the cube of the block side yields an inverse side gain. -/
private lemma rescale {b P Δ Ω d e m C : ℝ} (hb : 0 < b) (hp : 0 ≤ P)
    (hc : 0 ≤ C) (hd : d ≤ Δ) (he : e ≤ Ω / b^3) (hm : m ≤ 1) :
    b^4 * (C * (2*(P/b^2)^2*d + 2*(P/b^2)*e + m*(Nat.factorial 5:ℝ)*(P/b^2)^3)) ≤
      C * (2*P^2*Δ + 2*P*Ω/b + 120*P^3/b^2) := by
  calc
    _ ≤ b^4 * (C * (2*(P/b^2)^2*Δ + 2*(P/b^2)*(Ω/b^3) +
          1*(Nat.factorial 5:ℝ)*(P/b^2)^3)) := by gcongr
    _ = _ := by norm_num [Nat.factorial]; field_simp

/-- Uniform estimate through five derivatives after removing the
constant and linear response and summing the cost of a block of
volume b⁴. No dimension of the field or noise space enters the estimate. -/
theorem block_bound {f : F → G} {g : E × T → F} (A : E →L[ℝ] F)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) {b P Δ Ω : ℝ} (hb0 : 0 < b)
    (hK : IsCompact K) (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    {C : ℝ} (hc : 0 ≤ C) (hP : 0 ≤ P) (hL : P/b^2 ≤ 1) (ha : ‖A‖ ≤ P/b^2)
    {δ ε : T → ℝ} (hδ : IntegrableOn δ K) (hε : IntegrableOn ε K)
    (hd : ∀ t ∈ K, ‖g (0,t)‖ ≤ δ t)
    (he : ∀ t ∈ K, ‖fderiv ℝ (fun x => g (x,t)) 0 - A‖ ≤ ε t)
    (hb : ∀ t ∈ K, ∀ z ∈ segment ℝ (0:F) (g (0,t)), ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    (hf' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, i ≤ 5 →
      ‖iteratedFDeriv ℝ i f (g (z,t))‖ ≤ C)
    (hg' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ 5 →
      ‖iteratedFDeriv ℝ i (fun x => g (x,t)) z‖ ≤ (P/b^2)^i)
    (hm : volume.real K ≤ 1) (hd' : (∫ t in K, δ t) ≤ Δ)
    (he' : (∫ t in K, ε t) ≤ Ω/b^3)
    {z : E} (hz : z ∈ s) (hk : k ≤ 5) :
    b^4 * ‖iteratedFDeriv ℝ k
      (JetPullback.residual (fun x => ∫ t in K, f (g (x,t)))) z‖ ≤
      C * (2*P^2*Δ + 2*P*Ω/b + 120*P^3/b^2) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (rescale hb0 hP hc hd' he' hm)
  refine JetPullback.residual_bound hs h0 hr (n := 5) (by decide)
    (smooth (f := f ∘ g) (hf.comp hg) hK) ?_ hk hz
  intro i hi hin w hw
  have hh := pullback A hs h0 hr (by decide : 3 ≤ 5) hK hf hg hf0 hf1 hf2
    hc hL ha hδ hε hd he hb hf' hg' hw hin
  rw [ite_eq_right (not_lt.mpr hi)] at hh
  exact hh

end Mettapedia.ProbabilityTheory.CompactMarginal
