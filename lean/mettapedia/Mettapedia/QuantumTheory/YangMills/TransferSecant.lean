import Mettapedia.QuantumTheory.YangMills.VacuumBand
import Mettapedia.QuantumTheory.YangMills.ThermalConvexity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparing growth on cubes to a change in one period

Only cyclicity and convexity on each positive ray are needed. Both
the trace and the log trace satisfy the comparison. The proof does
not differentiate energies as functions of the three spatial sides.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

structure CutConvex (F : Boxes) : Prop where
  rotate : ∀ a b c d, F a b c d = F b c d a
  cut : ∀ b c d, 0 < b → 0 < c → 0 < d → ConvexOn ℝ (Ioi 0) (fun t => F t b c d)

def logBox (Z : Boxes) : Boxes := fun a b c d => log (Z a b c d)

variable {ι : Type*} {Z : Boxes} {E : Energy ι}

theorem Law.convex_log (h : Law Z E) : CutConvex (logBox Z) := by
  refine ⟨fun _ _ _ _ => congrArg log (h.rotate ..), ?_⟩
  intro b c d hb hc hd
  obtain ⟨i,_⟩ := h.cube b hb
  let : Nonempty ι := ⟨i⟩
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hp : 0 < s*x+t*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy hs ht hst
  apply Momentum.trace_mix (h.cut _ _ _ _ hx hb hc hd) (h.cut _ _ _ _ hy hb hc hd)
    (p := s) (q := t) _ hs ht hst
  refine (h.cut _ _ _ _ hp hb hc hd).congr_fun fun j => ?_
  congr 1
  ring

theorem Law.convex_trace (h : Law Z E) : CutConvex Z := by
  refine ⟨h.rotate, ?_⟩
  intro b c d hb hc hd
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hp : 0 < s*x+t*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy hs ht hst
  refine hasSum_le ?_ (h.cut _ _ _ _ hp hb hc hd)
    (((h.cut _ _ _ _ hx hb hc hd).mul_left s).add ((h.cut _ _ _ _ hy hb hc hd).mul_left t))
  intro i
  have H := convexOn_exp.2 (mem_univ (-x*E b c d i)) (mem_univ (-y*E b c d i)) hs ht hst
  simp only [smul_eq_mul] at H ⊢
  convert! H using 2
  ring

namespace CutConvex

private lemma joint {u : ℝ → ℝ} {a : ℝ} {F : ℝ → ℝ → ℝ}
    (hu : ContinuousAt u a) (hp : 0 < u a)
    (hc : ∀ᶠ z in 𝓝 a, ConvexOn ℝ (Ioi 0) (fun t => F t z))
    (hf : ∀ t, 0 < t → ContinuousAt (F t) a) :
    ContinuousAt (fun z => F (u z) z) a := by
  let L := u a/2
  let R := 2*u a
  have hl : 0 < L := by unfold L; positivity
  have h₁ : L < u a := by unfold L; linarith
  have h₂ : u a < R := by unfold R; linarith
  let D := fun t z => (F t z - F (u a) z) / (t-u a)
  have hd (t) (ht : 0 < t) : ContinuousAt (D t) a :=
    ((hf t ht).sub (hf _ hp)).div_const _
  let M z := |D L z| + |D R z|
  have hm : ContinuousAt M a := (hd _ hl).abs.add (hd _ (hp.trans h₂)).abs
  have hz : Tendsto (fun z => M z * |u z - u a|) (𝓝 a) (𝓝 0) := by
    simpa using hm.tendsto.mul (hu.tendsto.sub_const (u a)).abs
  have he : Tendsto (fun z => F (u z) z - F (u a) z) (𝓝 a) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hz.neg) hz ?_ ?_ <;>
      filter_upwards [hc,hu.eventually (Ioo_mem_nhds h₁ h₂)] with z hzc hzu
    all_goals
      have hh : |F (u z) z - F (u a) z| ≤ M z * |u z-u a| := by
        by_cases h : u z = u a
        · simp [h]
        have hzl := hl.trans hzu.1
        have h3 := hzc.secant_mono hp hl hzl h₁.ne h hzu.1.le
        have h4 := hzc.secant_mono hp hzl (hp.trans h₂) h h₂.ne' hzu.2.le
        have h5 : |D (u z) z| ≤ M z := by
          apply abs_le.mpr
          change D L z ≤ D (u z) z at h3
          change D (u z) z ≤ D R z at h4
          unfold M
          constructor <;> linarith [neg_le_abs (D L z),le_abs_self (D R z),
            abs_nonneg (D L z),abs_nonneg (D R z)]
        have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (u z-u a))
        rwa [← abs_mul,show D (u z) z * (u z-u a) = F (u z) z - F (u a) z from
          div_mul_cancel₀ _ (sub_ne_zero.mpr h)] at h6
      first | exact (abs_le.mp hh).1 | exact (abs_le.mp hh).2
  unfold ContinuousAt
  simpa only [zero_add,sub_add_cancel] using he.add (hf _ hp).tendsto

variable {F : Boxes} (h : CutConvex F) {x y : ℝ}
include h

private lemma first {a b c d : ℝ → ℝ}
    (ha : ContinuousAt a x) (h₁ : 0 < a x)
    (hb : ∀ᶠ z in 𝓝 x, 0 < b z) (hc : ∀ᶠ z in 𝓝 x, 0 < c z)
    (hd : ∀ᶠ z in 𝓝 x, 0 < d z)
    (hf : ∀ t, 0 < t → ContinuousAt (fun z => F (b z) (c z) (d z) t) x) :
    ContinuousAt (fun z => F (a z) (b z) (c z) (d z)) x := by
  refine joint (F := fun t z => F t (b z) (c z) (d z)) ha h₁ ?_ ?_
  · filter_upwards [hb,hc,hd] with z h₂ h₃ h₄ using h.cut _ _ _ h₂ h₃ h₄
  · intro t ht
    simpa only [h.rotate t] using hf t ht

lemma continuous {a b c d : ℝ → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (h₁ : 0 < a x) (h₂ : 0 < b x) (h₃ : 0 < c x) (h₄ : 0 < d x) :
    ContinuousAt (fun z => F (a z) (b z) (c z) (d z)) x := by
  have eb := hb.eventually (lt_mem_nhds h₂)
  have ec := hc.eventually (lt_mem_nhds h₃)
  have ed := hd.eventually (lt_mem_nhds h₄)
  refine h.first ha h₁ eb ec ed fun t ht => ?_
  refine h.first hb h₂ ec ed (Eventually.of_forall fun _ => ht) fun u hu => ?_
  refine h.first hc h₃ ed (Eventually.of_forall fun _ => ht)
    (Eventually.of_forall fun _ => hu) fun v hv => ?_
  refine h.first hd h₄ (Eventually.of_forall fun _ => ht) (Eventually.of_forall fun _ => hu)
    (Eventually.of_forall fun _ => hv) fun _ _ => continuousAt_const

lemma continuous_cube (hx : 0 < x) : ContinuousAt (diagonal F) x :=
  h.continuous continuousAt_id continuousAt_id continuousAt_id continuousAt_id hx hx hx hx

private lemma secant {u v w : ℝ → ℝ} (hx : 0 < x) (hy : x < y)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hw : ContinuousAt w x)
    (h₁ : u x = x) (h₂ : v x = x) (h₃ : w x = x)
    {r : ℝ} (hr : (F y x x x - diagonal F x)/(y-x) < r) :
    ∀ᶠ z in 𝓝[>] x, (F z (u z) (v z) (w z) - F x (u z) (v z) (w z))/(z-x) < r := by
  have hu' : 0 < u x := h₁.symm ▸ hx
  have hv' : 0 < v x := h₂.symm ▸ hx
  have hw' : 0 < w x := h₃.symm ▸ hx
  have hL := h.continuous continuousAt_const hu hv hw (hx.trans hy) hu' hv' hw'
  have hR := h.continuous continuousAt_const hu hv hw hx hu' hv' hw'
  have ht := ((hL.sub hR).div_const (y-x)).eventually
    (gt_mem_nhds (show (F y (u x) (v x) (w x) - F x (u x) (v x) (w x))/(y-x) < r by
      rwa [h₁,h₂,h₃]))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy),
    ht.filter_mono nhdsWithin_le_nhds, (hu.eventually (lt_mem_nhds hu')).filter_mono
      nhdsWithin_le_nhds, (hv.eventually (lt_mem_nhds hv')).filter_mono nhdsWithin_le_nhds,
      (hw.eventually (lt_mem_nhds hw')).filter_mono nhdsWithin_le_nhds] with z hz hz' H h₄ h₅ h₆
  have he : x < z := hz
  exact ((h.cut _ _ _ h₄ h₅ h₆).secant_mono hx (hx.trans he) (hx.trans hy)
    he.ne' hy.ne' (le_of_lt hz')).trans_lt H

/-- The diagonal upper right slope is controlled by one finite secant. -/
theorem cube_slope (hx : 0 < x) (hy : x < y)
    {r : ℝ} (hr : 4*((F y x x x - diagonal F x)/(y-x)) < r) :
    ∀ᶠ z in 𝓝[>] x, slope (diagonal F) x z < r := by
  have he : (F y x x x - diagonal F x)/(y-x) < r/4 := by linarith
  have hi : ContinuousAt (fun z : ℝ => z) x := continuousAt_id
  have hc : ContinuousAt (fun _ : ℝ => x) x := continuousAt_const
  filter_upwards [h.secant hx hy hc hc hc rfl rfl rfl he, h.secant hx hy hc hc hi rfl rfl rfl he,
    h.secant hx hy hc hi hi rfl rfl rfl he, h.secant hx hy hi hi hi rfl rfl rfl he]
    with z h0 h1 h2 h3
  rw [h.rotate z x x x] at h0
  rw [h.rotate z x x z] at h1
  rw [h.rotate z x z z] at h2
  rw [slope_def_field,diagonal,diagonal]
  simp only [sub_div] at h0 h1 h2 h3 ⊢
  linarith only [h0,h1,h2,h3]

/-- Integrate a uniform upper bound for the cost of stretching time by a
fixed factor. The coefficient can have either sign. -/
theorem growth (hx : 0 < x) (hxy : x ≤ y) {r c : ℝ} (hr : 1 < r)
    (hu : ∀ t ∈ Ico x y, F (r*t) t t t - diagonal F t ≤ (r-1)*c) :
    diagonal F y - diagonal F x ≤ 4*c*(log y - log x) := by
  let K := fun t => diagonal F x + 4*c*(log t - log x)
  have hc : ContinuousOn (diagonal F) (Icc x y) :=
    fun t ht => (h.continuous_cube (hx.trans_le ht.1)).continuousWithinAt
  have hd (t) (ht : x ≤ t) : HasDerivAt K (4*c*t⁻¹) t :=
    (((hasDerivAt_log (hx.trans_le ht).ne').sub_const (log x)).const_mul (4*c)).const_add _
  have hb : ContinuousOn K (Icc x y) := fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
  have hh : diagonal F y ≤ K y := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hc
      (by simp [K] : diagonal F x ≤ K x) hb (B' := fun t => 4*c*t⁻¹)
      (fun t ht => (hd t ht.1).hasDerivWithinAt) ?_ ⟨hxy,le_rfl⟩
    intro t ht s hs
    have ht' := hx.trans_le ht.1
    have hd' : t < r*t := by nlinarith
    apply Eventually.frequently
    apply h.cube_slope ht' hd'
    refine lt_of_le_of_lt ?_ hs
    have he := div_le_div_of_nonneg_right (hu t ht) (sub_nonneg.mpr hd'.le)
    have hne : r-1 ≠ 0 := by linarith
    have hrr : r*t-t = (r-1)*t := by ring
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by
      rw [hrr]
      field_simp)
  unfold K at hh
  linarith

end CutConvex

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
