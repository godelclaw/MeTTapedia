import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Pulling back a function whose Hessian vanishes on a subspace

Suppose a map has small derivatives, and at the origin its differential
is close to a linear map whose range is null for the Hessian of the
outer function. The quadratic response then pays for the error in
the differential. The estimate includes a displacement of the origin,
all nonlinear derivatives up to any fixed finite order, and the values
on a convex set. All norms are operator norms, with no dimension factors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Analysis.JetPullback

open ContinuousLinearMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C L δ ε : ℝ} {n : ℕ}

private lemma bilinear (H : F →L[ℝ] F →L[ℝ] G) (hH : ‖H‖ ≤ C) (x y : F) :
    ‖H x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  (H x).le_of_opNorm_le (H.le_of_opNorm_le hH x) y

/-- Only the restriction of the bilinear form to two lifted directions
has to vanish. Neither individual direction has to be in its kernel. -/
theorem mixed (H K : F →L[ℝ] F →L[ℝ] G) (T A : E →L[ℝ] F)
    (hH : ‖H‖ ≤ C) (hK : ‖K - H‖ ≤ C * δ)
    (hT : ‖T‖ ≤ L) (hA : ‖A‖ ≤ L) (he : ‖T - A‖ ≤ ε)
    (hz : ∀ x y, H (A x) (A y) = 0) (x y : E) :
    ‖K (T x) (T y)‖ ≤ C * (δ * L^2 + 2 * L * ε) * ‖x‖ * ‖y‖ := by
  have hc := (norm_nonneg H).trans hH
  have hcδ := (norm_nonneg (K-H)).trans hK
  have hL := (norm_nonneg T).trans hT
  have hε := (norm_nonneg (T-A)).trans he
  have heq : K (T x) (T y) = (K-H) (T x) (T y) + H ((T-A) x) (T y) +
      H (A x) ((T-A) y) := by
    simp only [sub_apply, map_sub, hz]
    abel
  rw [heq]
  calc
    _ ≤ ‖(K-H) (T x) (T y)‖ + ‖H ((T-A) x) (T y)‖ +
        ‖H (A x) ((T-A) y)‖ :=
      (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ C*δ * (L*‖x‖) * (L*‖y‖) + C * (ε*‖x‖) * (L*‖y‖) +
        C * (L*‖x‖) * (ε*‖y‖) := by
      have ht := T.le_of_opNorm_le hT
      have ha := A.le_of_opNorm_le hA
      have hr := (T-A).le_of_opNorm_le he
      refine add_le_add (add_le_add ((bilinear _ hK _ _).trans ?_)
        ((bilinear _ hH _ _).trans ?_)) ((bilinear _ hH _ _).trans ?_)
      all_goals gcongr <;> first | apply ht | apply ha | apply hr
    _ = _ := by ring

private lemma second_comp (f : F → G) (g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z x y : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z x y =
      fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z x y) +
        fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z x) (fderiv ℝ g z y) := by
  have hf1 := hf.differentiable (by decide)
  have hg1 := hg.differentiable (by decide)
  have hf2 := (hf.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have hg2 := (hg.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have hd : fderiv ℝ (f ∘ g) =
      fun z => ((fderiv ℝ f ∘ g) z).comp (fderiv ℝ g z) := by
    funext w
    exact fderiv_comp _ (hf1 _) (hg1 _)
  rw [hd, fderiv_clm_comp ((hf2.comp hg1) z) (hg2 z),
    fderiv_comp _ (hf2 _) (hg1 _)]
  rfl

private lemma difference {f : E → F} (hf : ContDiff ℝ 1 f)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hb : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ C) {x : E} (hx : x ∈ s) :
    ‖f x - f 0‖ ≤ C * ‖x‖ := by
  simpa only [sub_zero] using hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by decide) z) hb h0 hx

lemma hessian_norm (f : E → F) (z : E) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

private lemma deriv_difference {f : E → F} (hf : ContDiff ℝ 2 f)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hb : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) {x : E} (hx : x ∈ s) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ C * ‖x‖ := by
  apply difference (hf.fderiv_right (m := 1) le_rfl) hs h0 _ hx
  simpa only [hessian_norm] using hb

/-- The constant, linear and quadratic estimates at the origin. -/
theorem center {f : F → G} {g : E → F} (A : E →L[ℝ] F)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    (hc : 0 ≤ C) (hL : L ≤ 1) (ha : ‖A‖ ≤ L)
    (hδ : ‖g 0‖ ≤ δ) (he : ‖fderiv ℝ g 0 - A‖ ≤ ε)
    (hb : ∀ z ∈ segment ℝ (0:F) (g 0), ∀ k : ℕ, k ≤ 3 →
      ‖iteratedFDeriv ℝ k f z‖ ≤ C)
    (ht : ‖fderiv ℝ g 0‖ ≤ L) (hu : ‖fderiv ℝ (fderiv ℝ g) 0‖ ≤ L^2) :
    ‖(f ∘ g) 0‖ ≤ C * δ ∧ ‖fderiv ℝ (f ∘ g) 0‖ ≤ C * δ ∧
    ‖fderiv ℝ (fderiv ℝ (f ∘ g)) 0‖ ≤ C * (2 * δ * L^2 + 2 * L * ε) := by
  have hd := (norm_nonneg _).trans hδ
  have hl := (norm_nonneg _).trans ht
  have hε := (norm_nonneg _).trans he
  have hz : (0:F) ∈ segment ℝ (0:F) (g 0) := left_mem_segment _ _ _
  have hx : g 0 ∈ segment ℝ (0:F) (g 0) := right_mem_segment _ _ _
  have hs := convex_segment (𝕜 := ℝ) (0:F) (g 0)
  have hc1 := hf.fderiv_right (m := 2) le_rfl
  have h0 := difference (hf.of_le (show (1 : WithTop ENat) ≤ 3 by decide)) hs hz
    (C := C) (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact hb z hz 1 (by decide)) hx
  have h1 := deriv_difference (hf.of_le (show (2 : WithTop ENat) ≤ 3 by decide)) hs hz
    (C := C) (fun z hz => hb z hz 2 (by decide)) hx
  have h2 := deriv_difference hc1 hs hz
    (C := C) (fun z hz => by rw [norm_iteratedFDeriv_fderiv]; exact hb z hz 3 (by decide)) hx
  rw [hf0, sub_zero] at h0
  rw [hf1, sub_zero] at h1
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hδ hc)
  refine ⟨h0.trans (mul_le_mul_of_nonneg_left hδ hc), ?_, ?_⟩
  · rw [fderiv_comp _ (hf.differentiable (by decide) _) (hg.differentiable (by decide) _)]
    exact (opNorm_comp_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ht.trans hL)).trans h1')
  have hm := mixed (fderiv ℝ (fderiv ℝ f) 0) (fderiv ℝ (fderiv ℝ f) (g 0))
    (fderiv ℝ g 0) A (by rw [hessian_norm]; exact hb 0 hz 2 (by decide))
    (h2.trans (mul_le_mul_of_nonneg_left hδ hc)) ht ha he hf2
  refine opNorm_le_bound _ (by positivity) fun x =>
    opNorm_le_bound _ (by positivity) fun y => ?_
  rw [second_comp f g (hf.of_le (by decide)) hg]
  refine (norm_add_le ..).trans ((add_le_add
    ((fderiv ℝ f (g 0)).le_of_opNorm_le h1' _) (hm x y)).trans ?_)
  have hu' := bilinear _ hu x y
  calc
    _ ≤ C*δ*(L^2*‖x‖*‖y‖) + C * (δ * L^2 + 2*L*ε) * ‖x‖ * ‖y‖ := by gcongr
    _ = _ := by ring

private lemma descend {f : E → F} {s : Set E} {k : ℕ} {a b : ℝ} (hf : ContDiff ℝ n f)
    (hk : k < n) (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1)
    (ha : ‖iteratedFDeriv ℝ k f 0‖ ≤ a)
    (hb : ∀ x ∈ s, ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ b) :
    ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ a + b := by
  intro x hx
  have hd := hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast hk)
  have h := hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (C := b) (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hb z hz) h0 hx
  rw [sub_zero] at h
  have hp := mul_le_of_le_one_right ((norm_nonneg _).trans (hb x hx)) (hr x hx)
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans hp) ha)

/-- The pullback bound at every order through n. The only required estimates
on the outer function are at the image points and on the segment from zero
to the image of zero. The test set can be a single segment. -/
theorem pullback {f : F → G} {g : E → F} (A : E →L[ℝ] F)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) (hn : 3 ≤ n)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    (hc : 0 ≤ C) (hL : L ≤ 1) (ha : ‖A‖ ≤ L)
    (hδ : ‖g 0‖ ≤ δ) (he : ‖fderiv ℝ g 0 - A‖ ≤ ε)
    (hb : ∀ z ∈ segment ℝ (0:F) (g 0), ∀ k : ℕ, k ≤ 3 →
      ‖iteratedFDeriv ℝ k f z‖ ≤ C)
    (hf' : ∀ z ∈ s, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k f (g z)‖ ≤ C)
    (hg' : ∀ z ∈ s, ∀ k : ℕ, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k g z‖ ≤ L^k)
    {z : E} (hz : z ∈ s) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (f ∘ g) z‖ ≤ C * ((if k < 2 then 4 else 2*L^2)*δ +
      2*L*ε + n.factorial * L^3) := by
  have hd := (norm_nonneg _).trans hδ
  have hl := (norm_nonneg _).trans ha
  have hε := (norm_nonneg _).trans he
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast hn)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (show 2 ≤ n by omega))
  obtain ⟨hb0,hb1,hb2⟩ := center A hf3 hg2 hf0 hf1 hf2 hc hL ha hδ he hb
    (by simpa using hg' 0 h0 1 le_rfl (by omega))
    (by rw [hessian_norm]; exact hg' 0 h0 2 (by decide) (by omega))
  let M := (n.factorial:ℝ) * C * L^3
  have hi (j : ℕ) (hj : 3 ≤ j) (hjn : j ≤ n) (x : E) (hx : x ∈ s) :
      ‖iteratedFDeriv ℝ j (f ∘ g) x‖ ≤ M := by
    refine (norm_iteratedFDeriv_comp_le hf hg (by exact_mod_cast hjn) x
      (fun i hi => hf' x hx i (hi.trans hjn))
      (fun i h1 hi => hg' x hx i h1 (hi.trans hjn))).trans ?_
    have hfac : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hjn
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hc)
      (pow_le_pow_of_le_one hl hL hj) (by positivity) (by positivity)
  have hfg := hf.comp hg
  have h2 := descend hfg (show 2 < n by omega) hs h0 hr
    (a := C * (2 * δ * L^2 + 2 * L * ε)) (by rw [← hessian_norm]; exact hb2)
    (hi 3 le_rfl hn)
  have h1 := descend hfg (show 1 < n by omega) hs h0 hr
    (a := C * δ) (by rw [norm_iteratedFDeriv_one]; exact hb1) h2
  have hzero := descend hfg (show 0 < n by omega) hs h0 hr
    (a := C * δ) (by rw [norm_iteratedFDeriv_zero]; exact hb0) h1
  have ht : C*δ + (C*δ + (C * (2*δ*L^2 + 2*L*ε) + M)) ≤
      C * (4*δ + 2*L*ε + n.factorial * L^3) := by
    have hu : L^2 ≤ 1 := pow_le_one₀ hl hL
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ C*δ by positivity)]
  rcases k with _|_|k
  · exact (hzero z hz).trans ht
  · exact (le_add_of_nonneg_of_le (by positivity) (h1 z hz)).trans ht
  · rw [ite_eq_right (by omega)]
    have heq : C * (2*δ*L^2 + 2*L*ε) + M =
        C * (2*L^2*δ + 2*L*ε + n.factorial*L^3) := by unfold M; ring
    rw [← heq]
    cases k with
    | zero => exact h2 z hz
    | succ k => exact le_add_of_nonneg_of_le (by positivity) (hi _ (by omega) hk z hz)

/-- Remove the value and linear response at the origin. -/
def residual (f : E → F) (z : E) := f z - f 0 - fderiv ℝ f 0 z

private lemma deriv_residual {f : E → F} (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (residual f) = fun z => fderiv ℝ f z - fderiv ℝ f 0 := by
  funext z
  exact (((hf.differentiable (by decide) z).hasFDerivAt.sub_const (f 0)).sub
    ((fderiv ℝ f 0).hasFDerivAt)).fderiv

/-- After removing the affine part the higher derivative bound suffices
for every order on a convex set in the unit ball containing zero. -/
theorem residual_bound {f : E → F} {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) (hn : 2 ≤ n) (hf : ContDiff ℝ n f)
    (hb : ∀ i : ℕ, 2 ≤ i → i ≤ n → ∀ z ∈ s, ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    {k : ℕ} (hk : k ≤ n) {z : E} (hz : z ∈ s) :
    ‖iteratedFDeriv ℝ k (residual f) z‖ ≤ C := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast hn)
  have he := deriv_residual (hf2.of_le (by decide))
  have hev : fderiv ℝ (fderiv ℝ (residual f)) = fderiv ℝ (fderiv ℝ f) := by
    rw [he]
    funext w
    exact ((((hf2.fderiv_right (m := 1) le_rfl).differentiable
      (by decide) w).hasFDerivAt).sub_const (fderiv ℝ f 0)).fderiv
  have hi (i : ℕ) (hin : i+2 ≤ n) (w : E) (hw : w ∈ s) :
      ‖iteratedFDeriv ℝ (i+2) (residual f) w‖ ≤ C := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hev,
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hb _ (by omega) hin w hw
  have hd : ContDiff ℝ n (residual f) :=
    (hf.sub contDiff_const).sub (fderiv ℝ f 0).contDiff
  have h1 := descend hd (show 1 < n by omega) hs h0 hr (a := 0)
    (by rw [norm_iteratedFDeriv_one, he]; simp) (hi 0 hn)
  rw [zero_add] at h1
  rcases k with _|_|k
  · have hzero := descend hd (show 0 < n by omega) hs h0 hr (a := 0)
      (by rw [norm_iteratedFDeriv_zero]; simp [residual]) h1
    rw [zero_add] at hzero
    exact hzero z hz
  · exact h1 z hz
  · exact hi k hk z hz

end Mettapedia.Analysis.JetPullback
