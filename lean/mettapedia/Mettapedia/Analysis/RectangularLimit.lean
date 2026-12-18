import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Rectangular limits from two cube values

A pressure as a function of inverse periods is often increasing and
separately convex. We bound its variation all the way down to zero
by the difference at two constant arguments. In particular compact
convergence for positive inverse periods then extends to the faces
where any subset of the original periods goes to infinity.
-/

noncomputable section
set_option autoImplicit false

open Set Function Filter

namespace Mettapedia.Analysis.RectangularLimit

/-- The transformation from log integral to density in a reciprocal coordinate. -/
theorem perspective {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hc : ConvexOn ℝ (Ici a) g)
    (hm : AntitoneOn (fun x => g x / x) (Ici a)) :
    ConvexOn ℝ (Ioc 0 a⁻¹) (fun v => v * g v⁻¹) ∧
    MonotoneOn (fun v => v * g v⁻¹) (Ioc 0 a⁻¹) := by
  have inv {v : ℝ} (hv : v ∈ Ioc 0 a⁻¹) : v⁻¹ ∈ Ici a :=
    (le_inv_comm₀ ha hv.1).mpr hv.2
  constructor
  · refine ⟨convex_Ioc _ _, ?_⟩
    intro x hx y hy s t hs ht hst
    have hu := (convex_Ioc (𝕜 := ℝ) 0 a⁻¹) hx hy hs ht hst
    simp only [smul_eq_mul] at hu ⊢
    let u := s*x + t*y
    have hp : 0 < u := hu.1
    have hx' := hx.1
    have hy' := hy.1
    have hz : s*x/u + t*y/u = 1 := by rw [←add_div, div_self hp.ne']
    have hv := hc.2 (inv hx) (inv hy)
      (div_nonneg (mul_nonneg hs hx'.le) hp.le)
      (div_nonneg (mul_nonneg ht hy'.le) hp.le) hz
    simp only [smul_eq_mul] at hv
    have he : s*x/u*x⁻¹ + t*y/u*y⁻¹ = u⁻¹ := by
      field_simp
      linarith
    rw [he] at hv
    have hb := mul_le_mul_of_nonneg_left hv hp.le
    rw [mul_add, ←mul_assoc u, mul_div_cancel₀ _ hp.ne', ←mul_assoc u,
      mul_div_cancel₀ _ hp.ne'] at hb
    simpa only [u, mul_assoc] using hb
  · intro x hx y hy hxy
    simpa only [div_eq_mul_inv, inv_inv, mul_comm] using
      hm (inv hy) (inv hx) (inv_anti₀ hx.1 hxy)

variable {ι : Type*} {R C : ℝ} {f : (ι → ℝ) → ℝ} {x y : ι → ℝ}

/-- The box of positive inverse periods of size at most R. -/
def box (R : ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 R}

variable [DecidableEq ι]

/-- Monotonicity and convexity on lines parallel to a coordinate axis. -/
structure Shape (f : (ι → ℝ) → ℝ) (R : ℝ) : Prop where
  mono : MonotoneOn f (box R)
  convex : ∀ x ∈ box R, ∀ i, ConvexOn ℝ (Ioc 0 R) (fun t => f (update x i t))

omit [DecidableEq ι] in
private theorem bigger (hr : 0 < R) (hx : x ∈ box R) : x ∈ box (2*R) :=
  fun i => ⟨(hx i).1, (hx i).2.trans (by linarith)⟩

private theorem update_mem (hx : x ∈ box R) (i : ι) {t : ℝ} (ht : t ∈ Ioc 0 R) :
    update x i t ∈ box R := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [update_of_ne h] using hx j

private theorem top (hf : Shape f R) (hr : 0 < R) (hx : x ∈ box R) :
    f x ≤ f (fun _ => R) :=
  hf.mono hx (fun _ => ⟨hr, le_rfl⟩) (fun i => (hx i).2)

private theorem rise (hf : Shape f (2*R)) (hr : 0 < R) (hx : x ∈ box R)
    (i : ι) {t : ℝ} (ht : t ∈ Icc (x i) R) :
    0 ≤ f (update x i t) - f x ∧
    (f (update x i t) - f x) * R ≤
      (f (fun _ => 2*R) - f (update x i t)) * (t - x i) := by
  have h := bigger hr hx
  have hu : x ≤ update x i t := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using ht.1
    · simp [update_of_ne hj]
  have hb := sub_nonneg.mpr (hf.mono h
    (bigger hr (update_mem hx i ⟨(hx i).1.trans_le ht.1, ht.2⟩)) hu)
  refine ⟨hb, ?_⟩
  rcases ht.1.eq_or_lt with he|hl
  · simp [←he]
  have hp : 0 < 2 * R := by linarith
  have hw := (hf.convex x h i).secant_mono_aux1 (h i)
    (show 2*R ∈ Ioc 0 (2*R) from ⟨hp, le_rfl⟩) hl (ht.2.trans_lt (by linarith))
  rw [update_eq_self] at hw
  have hz := top hf hp (update_mem h i ⟨hp, le_rfl⟩)
  linarith only [hw, mul_le_mul_of_nonneg_left (show R ≤ 2*R - t by linarith [ht.2]) hb,
    mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hl.le)]

private theorem lower (hf : Shape f (2*R)) (hr : 0 < R) (s : Finset ι)
    (hx : x ∈ box R) (hs : ∀ i ∉ s, x i = R) :
    f (fun _ => 2*R) - f x ≤
      2^s.card * (f (fun _ => 2*R) - f (fun _ => R)) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : x = fun _ => R := funext fun i => hs i (by simp)
    simp [this]
  | @insert i s hi ih =>
    have hy := update_mem hx i (show R ∈ Ioc 0 R from ⟨hr, le_rfl⟩)
    have h := ih hy (by
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · rw [update_of_ne hji]
        exact hs j (by simp [hji, hj]))
    have h₁ := (rise hf hr hx i ⟨(hx i).2, le_rfl⟩).2
    have h₂ := mul_le_mul_of_nonneg_right (top hf (by linarith) (bigger hr hy)) (hx i).1.le
    have h₃ : f (update x i R) - f x ≤ f (fun _ => 2*R) - f (update x i R) := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [h₁,h₂]
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    linarith only [h, h₃]

variable [Fintype ι]

/-- It suffices to compare the values at the two opposite corners
of the cube with coordinates between R and 2R. -/
theorem Shape.oscillation (hf : Shape f (2*R)) (hr : 0 < R) (hx : x ∈ box R) :
    f (fun _ => 2*R) - f x ≤
      2^Fintype.card ι * (f (fun _ => 2*R) - f (fun _ => R)) := by
  simpa using lower hf hr Finset.univ hx (by simp)

private theorem step (hf : Shape f (2*R)) (hr : 0 < R)
    (hc : f (fun _ => 2*R) - f (fun _ => R) ≤ C)
    (hx : x ∈ box R) (i : ι) {t : ℝ} (ht : t ∈ Ioc 0 R) (hle : x i ≤ t) :
    |f (update x i t) - f x| ≤ 2^Fintype.card ι * C / R * |t-x i| := by
  obtain ⟨hl,hu⟩ := rise hf hr hx i ⟨hle,ht.2⟩
  have hc' := (hf.oscillation hr (update_mem hx i ht)).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr hle), div_mul_eq_mul_div,
    le_div_iff₀ hr]
  exact hu.trans (mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hle))

private theorem change (hf : Shape f (2*R)) (hr : 0 < R)
    (hc : f (fun _ => 2*R) - f (fun _ => R) ≤ C)
    (hx : x ∈ box R) (i : ι) {t : ℝ} (ht : t ∈ Ioc 0 R) :
    |f (update x i t) - f x| ≤ 2^Fintype.card ι * C / R * |t-x i| := by
  rcases le_total (x i) t with h|h
  · exact step hf hr hc hx i ht h
  · have h' := step hf hr hc (update_mem hx i ht) i (hx i) (by simpa using h)
    rw [update_idem, update_eq_self, update_self, abs_sub_comm (f x), abs_sub_comm (x i)] at h'
    exact h'

/-- The extension is global. Its values on the closed box are unique. -/
theorem Shape.extend (hf : Shape f (2*R)) (hr : 0 < R) (hC : 0 ≤ C)
    (hc : f (fun _ => 2*R) - f (fun _ => R) ≤ C) :
    ∃ g, LipschitzWith ((Fintype.card ι : ℝ) * (2^Fintype.card ι * C / R)).toNNReal g ∧
      EqOn f g (box R) := by
  apply LipschitzOnWith.extend_real
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  let K := 2^Fintype.card ι * C / R
  let z (s : Finset ι) := fun i => if i ∈ s then y i else x i
  have hz (s : Finset ι) : z s ∈ box R := by
    intro i
    dsimp [z]
    split
    · exact hy i
    · exact hx i
  have hb (s : Finset ι) : |f (z s) - f x| ≤ s.card * K * dist x y := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have he : z (insert i s) = update (z s) i (y i) := by
        ext j
        by_cases h : j = i
        · simp [h, z]
        · simp [z, h, update_of_ne]
      have h := change hf hr hc (hz s) i (hy i)
      have hd : |y i - z s i| ≤ dist x y := by
        rw [dist_comm]
        simpa [Real.dist_eq, z, hi] using (dist_le_pi_dist y x i)
      rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have he' := h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
      have ht := abs_sub_le (f (update (z s) i (y i))) (f (z s)) (f x)
      unfold K at *
      linarith only [ht, he', ih]
  rw [Real.dist_eq, abs_sub_comm]
  simpa [K,z] using hb Finset.univ

omit [DecidableEq ι] in
/-- Uniform convergence away from the zero faces and a common Lipschitz bound
give convergence on the entire closed box, including all its corners. -/
theorem tendstoUniformlyOn_closed {α : Type*} {l : Filter α} {F : α → (ι → ℝ) → ℝ}
    {K : NNReal} (hr : 0 < R) (hf : LipschitzWith K f)
    (hF : ∀ᶠ n in l, LipschitzWith K (F n))
    (h : ∀ δ ∈ Ioc 0 R, TendstoUniformlyOn F f l {x | ∀ i, x i ∈ Icc δ R}) :
    TendstoUniformlyOn F f l {x | ∀ i, x i ∈ Icc 0 R} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := min R (ε / (4 * (K + 1 : ℝ)))
  have hp : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ R := min_le_left _ _
  have hb : (K : ℝ) * δ ≤ ε/4 := by
    have := (le_div_iff₀ (by positivity)).mp
      (show δ ≤ ε / (4 * (K + 1 : ℝ)) from min_le_right _ _)
    linarith
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp
      (h δ ⟨hp, hd⟩) (ε/2) (by linarith)] with n hn hn' x hx
  let y (i : ι) := max δ (x i)
  have hy : ∀ i, y i ∈ Icc δ R :=
    fun i => ⟨le_max_left _ _, max_le hd (hx i).2⟩
  have he : dist y x ≤ δ := by
    apply (dist_pi_le_iff hp.le).mpr
    intro i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
    exact sub_le_iff_le_add.mpr (max_le (by linarith [(hx i).1]) (by linarith))
  have he' := (mul_le_mul_of_nonneg_left he K.coe_nonneg).trans hb
  calc
    _ ≤ dist (f x) (f y) + (dist (f y) (F n y) + dist (F n y) (F n x)) :=
      (dist_triangle _ (f y) _).trans (add_le_add le_rfl (dist_triangle _ (F n y) _))
    _ < ε := by
      have ha := (hf.dist_le_mul y x).trans he'
      rw [dist_comm] at ha
      linarith only [ha, (hn.dist_le_mul y x).trans he', hn' y hy]

end Mettapedia.Analysis.RectangularLimit
