import MettapediaNS.CIVCirculation
import MettapediaNS.SwirlBudget

/-!
# Compact prelimit comparison for the circulation operator

The radial axis is a boundary face, not a location at which the singular
drift is tested. A positive tilted maximum lies in the radial--axial
interior. The terminal time is handled by the derivative from the left.
Only the nonnegative diffusion coefficients enter the comparison; no
uniform bound on the singular first-order coefficient is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCirculationComparison

open Set Filter Function
open CIVCirculation
open scoped Topology ContDiff

/-- The actual radial--axial rectangle, including its axis face. -/
def box (L : ℝ) : Set Plane := Icc 0 L ×ˢ Icc (-L) L

def innerBox (L : ℝ) : Set Plane := Ioo 0 L ×ˢ Ioo (-L) L

/-- Linearity uses derivatives of the genuine spatial slices and time
curves. Twice spatial differentiability justifies the second derivatives. -/
theorem operator_sub_at {J K : ℝ × Plane → ℝ} (δ : ℝ) (V W : ℝ × Plane → ℝ)
    (t : ℝ) (x : Plane) (hJ : ContDiffAt ℝ 2 (fun y => J (t, y)) x)
    (hK : ContDiffAt ℝ 2 (fun y => K (t, y)) x)
    (hJt : DifferentiableAt ℝ (fun s => J (s, x)) t)
    (hKt : DifferentiableAt ℝ (fun s => K (s, x)) t) :
    operator δ V W (fun p => J p - K p) t x =
      operator δ V W J t x - operator δ V W K t x := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => J (t, z)) y ∧
      DifferentiableAt ℝ (fun z => K (t, z)) y := by
    filter_upwards [hJ.eventually (by simp), hK.eventually (by simp)] with y hyJ hyK
    exact ⟨hyJ.differentiableAt (by norm_num), hyK.differentiableAt (by norm_num)⟩
  have he (v : Plane) : (fun y => fderiv ℝ (fun z => J (t, z) - K (t, z)) y v)
      =ᶠ[𝓝 x] (fun y => fderiv ℝ (fun z => J (t, z)) y v - fderiv ℝ (fun z => K (t, z)) y v) := by
    filter_upwards [hd] with y hy
    rw [fderiv_fun_sub hy.1 hy.2]
    rfl
  have hD (g : Plane → ℝ) (hg : ContDiffAt ℝ 2 g x) (v : Plane) :
      DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  unfold operator
  rw [deriv_fun_sub hJt hKt,
    fderiv_fun_sub (hJ.differentiableAt (by norm_num)) (hK.differentiableAt (by norm_num)),
    (he (1, 0)).fderiv_eq, (he (0, 1)).fderiv_eq,
    fderiv_fun_sub (hD _ hJ (1, 0)) (hD _ hK (1, 0)),
    fderiv_fun_sub (hD _ hJ (0, 1)) (hD _ hK (0, 1))]
  simp only [sub_apply]
  ring

/-- The global-slice statement is retained as a wrapper around local
calculus; no exterior smoothness is needed by the new consumer. -/
theorem operator_sub {J K : ℝ × Plane → ℝ} (δ : ℝ) (V W : ℝ × Plane → ℝ)
    (t : ℝ) (x : Plane) (hJ : ContDiff ℝ 2 (fun y => J (t, y)))
    (hK : ContDiff ℝ 2 (fun y => K (t, y)))
    (hJt : DifferentiableAt ℝ (fun s => J (s, x)) t)
    (hKt : DifferentiableAt ℝ (fun s => K (s, x)) t) :
    operator δ V W (fun p => J p - K p) t x =
      operator δ V W J t x - operator δ V W K t x :=
  operator_sub_at δ V W t x hJ.contDiffAt hK.contDiffAt hJt hKt

theorem operator_zero (δ : ℝ) (V W : ℝ × Plane → ℝ) (t : ℝ) (x : Plane) :
    operator δ V W (fun _ => 0) t x = 0 := by
  simp [operator]

theorem operator_neg {J : ℝ × Plane → ℝ} (δ : ℝ) (V W : ℝ × Plane → ℝ)
    (t : ℝ) (x : Plane) (hJ : ContDiff ℝ 2 (fun y => J (t, y)))
    (hJt : DifferentiableAt ℝ (fun s => J (s, x)) t) :
    operator δ V W (fun p => -J p) t x = -operator δ V W J t x := by
  simpa only [zero_sub, operator_zero] using
    operator_sub δ V W t x (J := fun _ => 0) (K := J) contDiff_const hJ
      (differentiableAt_const _) hJt

private theorem line_hasDerivAt (x v : Plane) (s : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v s := by
  simpa using (hasDerivAt_id s).smul_const v |>.const_add x

private theorem second_nonpos {g : Plane → ℝ} {x : Plane}
    (hg : ContDiffAt ℝ 2 g x) (hm : IsLocalMax g x) (v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x v ≤ 0 := by
  have hx : (fun s : ℝ => x + s • v) 0 = x := by simp
  have hc : ContinuousAt (fun s : ℝ => g (x + s • v)) 0 :=
    ContinuousAt.comp_of_eq hg.continuousAt (line_hasDerivAt x v 0).continuousAt hx
  have hm' : IsLocalMax (fun s : ℝ => g (x + s • v)) 0 := by
    have hh : IsLocalMax g ((fun s : ℝ => x + s • v) 0) := by rw [hx]; exact hm
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => x + s • v)
      hh (line_hasDerivAt x v 0).continuousAt
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd' : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x + s • v) := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using (line_hasDerivAt x v 0).continuousAt.tendsto
    exact ht.eventually hd
  have he : deriv (fun s : ℝ => g (x + s • v)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ g (x + s • v) v :=
    hd'.mono fun s hs => (hs.hasFDerivAt.comp_hasDerivAt s (line_hasDerivAt x v s)).deriv
  have hD : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have he2 : deriv (fun s : ℝ => fderiv ℝ g (x + s • v) v) 0 =
      fderiv ℝ (fun y => fderiv ℝ g y v) x v :=
    (hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_hasDerivAt x v 0) hx.symm).deriv
  have hh := SwirlBudget.deriv_deriv_nonpos_of_isLocalMax hm' hc
  rw [he.deriv_eq, he2] at hh
  exact hh

/-- A genuine subsolution of the circulation operator cannot exceed
zero inside a finite cylinder if its initial, axis and outer faces do
not. The top time face is included. -/
theorem nonpos_of_operator_nonpos_on_positive {w V W : ℝ × Plane → ℝ} (δ a b : ℝ)
    {K O : Set Plane} (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hc : ContinuousOn w (Icc a b ×ˢ K))
    (hi : ∀ x ∈ K, w (a, x) ≤ 0)
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ K, x ∉ O → w (t, x) ≤ 0)
    (hr : ∀ t ∈ Ioc a b, ∀ x ∈ O,
      ContDiffAt ℝ 2 (fun y => w (t, y)) x ∧ DifferentiableAt ℝ (fun s => w (s, x)) t)
    (hop : ∀ t ∈ Ioc a b, ∀ x ∈ O, 0 < w (t, x) → operator δ V W w t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, w (t, x) ≤ 0 := by
  intro t ht x hx
  by_contra hpos
  push Not at hpos
  have hab : 0 ≤ b - a := by linarith [ht.1, ht.2]
  let ε := w (t, x) / (2 * (b - a + 1))
  have hε : 0 < ε := div_pos hpos (by positivity)
  let G : ℝ × Plane → ℝ := fun p => w p - ε * (p.1 - a)
  have hGc : ContinuousOn G (Icc a b ×ˢ K) :=
    hc.sub ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
  have hGtx : 0 < G (t, x) := by
    have hh : ε * (t - a) ≤ w (t, x) / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [ht.1, ht.2]
    dsimp only [G]
    linarith
  have hcompact : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨p, hp, hm⟩ := hcompact.exists_isMaxOn ⟨(t, x), ht, hx⟩ hGc
  rcases p with ⟨s, y⟩
  have hs : s ∈ Icc a b := hp.1
  have hy : y ∈ K := hp.2
  have hGsy : 0 < G (s, y) := hGtx.trans_le (hm ⟨ht, hx⟩)
  have htilt : 0 ≤ ε * (s - a) := mul_nonneg hε.le (sub_nonneg.mpr hs.1)
  have hsa : a < s := by
    rcases eq_or_lt_of_le hs.1 with he | he
    · have hh : w (s, y) ≤ 0 := by rw [← he]; exact hi y hy
      dsimp only [G] at hGsy
      linarith
    · exact he
  have hsi : s ∈ Ioc a b := ⟨hsa, hs.2⟩
  have hyi : y ∈ O := by
    by_contra hn
    have hh := hb s hs y hy hn
    dsimp only [G] at hGsy
    linarith
  have hyn : K ∈ 𝓝 y :=
    Filter.mem_of_superset (hO.mem_nhds hyi) hOK
  have hmax : IsLocalMax (fun z => w (s, z)) y := by
    apply IsMaxOn.isLocalMax (s := K) _ hyn
    intro z hz
    change w (s, z) ≤ w (s, y)
    have hh : G (s, z) ≤ G (s, y) := hm (show (s, z) ∈ Icc a b ×ˢ K from ⟨hs, hz⟩)
    dsimp only [G] at hh
    linarith
  obtain ⟨hspace, htime⟩ := hr s hsi y hyi
  have hcrit : fderiv ℝ (fun z => w (s, z)) y = 0 := hmax.fderiv_eq_zero
  have hRR := second_nonpos hspace hmax (1, 0)
  have hZZ := second_nonpos hspace hmax (0, 1)
  have hop' := hop s hsi y hyi (by dsimp only [G] at hGsy; linarith)
  have hdt : deriv (fun r => w (r, y)) s ≤ 0 := by
    dsimp only [operator] at hop'
    rw [hcrit] at hop'
    simp only [zero_apply, mul_zero, add_zero] at hop'
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hZZ
    linarith
  let g : ℝ → ℝ := fun r => w (r, y)
  have hlim := htime.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ r in 𝓝[<] (0 : ℝ), ε ≤ r⁻¹ • (g (s + r) - g s) := by
    have hmem : Ioo (a - s) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [hmem] with r hrr
    have hs' : s + r ∈ Icc a b := ⟨by linarith [hrr.1], by linarith [hrr.2, hs.2]⟩
    have hh : G (s + r, y) ≤ G (s, y) :=
      hm (show (s + r, y) ∈ Icc a b ×ˢ K from ⟨hs', hy⟩)
    have he1 : G (s + r, y) = g (s + r) - ε * (s + r - a) := rfl
    have he2 : G (s, y) = g s - ε * (s - a) := rfl
    have hdiff : g (s + r) - g s ≤ ε * r := by linarith
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff_of_neg hrr.2]
    linarith
  have hge : ε ≤ deriv g s := ge_of_tendsto hlim hev
  change ε ≤ deriv (fun r => w (r, y)) s at hge
  linarith

/-- The circulation comparison on its original rectangle is the
special case where the operator inequality holds at every value. -/
theorem nonpos_of_operator_nonpos {w V W : ℝ × Plane → ℝ} (δ a b L : ℝ)
    (hc : ContinuousOn w (Icc a b ×ˢ box L))
    (hi : ∀ x ∈ box L, w (a, x) ≤ 0)
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ box L, x ∉ innerBox L → w (t, x) ≤ 0)
    (hr : ∀ t ∈ Ioc a b, ∀ x ∈ innerBox L,
      ContDiffAt ℝ 2 (fun y => w (t, y)) x ∧ DifferentiableAt ℝ (fun s => w (s, x)) t)
    (hop : ∀ t ∈ Ioc a b, ∀ x ∈ innerBox L, operator δ V W w t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ box L, w (t, x) ≤ 0 := by
  apply nonpos_of_operator_nonpos_on_positive δ a b
    (isCompact_Icc.prod isCompact_Icc) (isOpen_Ioo.prod isOpen_Ioo)
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hc hi hb hr
  exact fun t ht x hx _ => hop t ht x hx

/-- Comparison with a genuine supersolution, retaining all initial,
axis and outer-face hypotheses on the same finite cylinder. -/
theorem le_of_operator_le {J K V W : ℝ × Plane → ℝ} (δ a b L : ℝ)
    (hJc : ContinuousOn J (Icc a b ×ˢ box L))
    (hKc : ContinuousOn K (Icc a b ×ˢ box L))
    (hi : ∀ x ∈ box L, J (a, x) ≤ K (a, x))
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ box L, x ∉ innerBox L → J (t, x) ≤ K (t, x))
    (hs : ∀ t ∈ Ioc a b,
      ContDiff ℝ 2 (fun y => J (t, y)) ∧ ContDiff ℝ 2 (fun y => K (t, y)))
    (ht : ∀ t ∈ Ioc a b, ∀ x ∈ innerBox L,
      DifferentiableAt ℝ (fun s => J (s, x)) t ∧ DifferentiableAt ℝ (fun s => K (s, x)) t)
    (hop : ∀ t ∈ Ioc a b, ∀ x ∈ innerBox L,
      operator δ V W J t x ≤ operator δ V W K t x) :
    ∀ t ∈ Icc a b, ∀ x ∈ box L, J (t, x) ≤ K (t, x) := by
  have hh := nonpos_of_operator_nonpos (w := fun p => J p - K p) (V := V) (W := W)
    δ a b L (hJc.sub hKc) (fun x hx => sub_nonpos.mpr (hi x hx))
    (fun t ht x hx hn => sub_nonpos.mpr (hb t ht x hx hn))
    (fun t ht' x hx => ⟨((hs t ht').1.sub (hs t ht').2).contDiffAt,
      (ht t ht' x hx).1.sub (ht t ht' x hx).2⟩)
    (fun t ht' x hx => by
      rw [operator_sub δ V W t x (hs t ht').1 (hs t ht').2
        (ht t ht' x hx).1 (ht t ht' x hx).2]
      exact sub_nonpos.mpr (hop t ht' x hx))
  exact fun t ht' x hx => sub_nonpos.mp (hh t ht' x hx)

end Mettapedia.FluidDynamics.NavierStokes.CIVCirculationComparison
