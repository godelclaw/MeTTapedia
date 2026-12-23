import Mettapedia.Analysis.DominatedJets
import Mettapedia.QuantumTheory.YangMills.MaxwellAffineGauge
import Mettapedia.Combinatorics.PolymerGas.CoverBox
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Averaging the regular interaction in one four-dimensional group of blocks

The linear contribution of an incoming local function is the average of
its composition with the fluctuation chart. A short support uses the
vanishing of its affine Hessian at the trivial field. Longer supports
can use moving charts and a polynomial loss. A connected cover of the
enlarged projected support pays for that loss.

The inputs include the local estimates on the fluctuation charts. This
calculation concerns the term with a single incoming interaction. Terms
involving products or exceptional regions have separate estimates.
-/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Topology Finset Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.RegularBlockEstimate

open Mettapedia.Analysis Mettapedia.Combinatorics.PolymerGas CoverBox

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} {s : Set E} {k : ℕ}
    {B : Ω → ℝ} {C L : ℝ} {f : Ω → F → ℝ} {g : Ω → E → F}

/-- T approximates the first variation. The affine map A is where
the incoming Hessian vanishes. The two maps need not agree. -/
def LocalJet (f : F → ℝ) (g : E → F) (t : Set E) (A T : E →L[ℝ] F)
    (C L δ η : ℝ) : Prop :=
  ContDiff ℝ 5 f ∧ ContDiff ℝ 5 g ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
  (∀ y z, fderiv ℝ (fderiv ℝ f) 0 (A y) (A z) = 0) ∧
  ‖g 0‖ ≤ δ ∧ ‖fderiv ℝ g 0 - T‖ ≤ η ∧
  (∀ z ∈ segment ℝ (0:F) (g 0), ∀ i : ℕ, i ≤ 3 →
    ‖iteratedFDeriv ℝ i f z‖ ≤ C) ∧
  (∀ z ∈ t, ∀ i : ℕ, i ≤ 5 → ‖iteratedFDeriv ℝ i f (g z)‖ ≤ C) ∧
  (∀ z ∈ t, ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ‖iteratedFDeriv ℝ i g z‖ ≤ L^i)

def PointJet (f : F → ℝ) (g : E → F) (x : E) (C L : ℝ) : Prop :=
  ContDiff ℝ 5 f ∧ ContDiff ℝ 5 g ∧
  (∀ i : ℕ, i ≤ 5 → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ C) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ‖iteratedFDeriv ℝ i g x‖ ≤ L^i)

/-- The noise measure can include a cutoff. Its total mass enters only
in the last term and no division by this mass is needed. -/
theorem short (hμ : μ.real Set.univ ≤ 1) (hc : 0 ≤ C)
    (hj : DominatedJets μ (fun w => f w ∘ g w) s 5 B)
    (hs : s ∈ 𝓝 x) (hk : k ≤ 5)
    {t : Set E} (ht : Convex ℝ t) (h0 : (0:E) ∈ t) (hx : x ∈ t)
    (hr : ∀ z ∈ t, ‖z‖ ≤ 1)
    (A : E →L[ℝ] F) (ha : ‖A‖ ≤ L) (hl : L ≤ 1)
    {δ η : Ω → ℝ} (hd : Integrable δ μ) (he : Integrable η μ)
    (h : ∀ᵐ w ∂μ, LocalJet (f w) (g w) t A A C L (δ w) (η w)) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ w, f w (g w y) ∂μ) x‖ ≤
      C * (4 * (∫ w, δ w ∂μ) + 2 * L * (∫ w, η w ∂μ) + 120 * L^3) := by
  have hp := (norm_nonneg A).trans ha
  have hv : Integrable (fun w => 4 * δ w + 2 * L * η w) μ := (hd.const_mul 4).add (he.const_mul (2*L))
  refine (hj.norm_le hs hk ((hv.add (integrable_const (120*L^3))).const_mul C) ?_).trans ?_
  · filter_upwards [h] with w hw
    obtain ⟨hf,hg,hf0,hf1,hf2,hδ,hη,hb,hf',hg'⟩ := hw
    refine le_trans (JetPullback.pullback A ht h0 hr (n := 5) (by decide)
      hf hg hf0 hf1 hf2 hc hl ha hδ hη hb hf' hg' hx hk) ?_
    have ht' : (if k < 2 then 4 else 2*L^2) ≤ 4 := by split <;> nlinarith
    have := (norm_nonneg _).trans hδ
    rw [show (Nat.factorial 5:ℝ) = 120 by norm_num [Nat.factorial]]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right ht' this) _) _) hc
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hv (integrable_const _),
      integral_add (hd.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left (by positivity) hμ) _) hc

/-- Long supports require no cancellation or chart at the trivial field. -/
theorem long (hμ : μ.real Set.univ ≤ 1) (hc : 0 ≤ C) (hl : 1 ≤ L)
    (hj : DominatedJets μ (fun w => f w ∘ g w) s 5 B)
    (hs : s ∈ 𝓝 x) (hk : k ≤ 5)
    (h : ∀ᵐ w ∂μ, PointJet (f w) (g w) x C L) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ w, f w (g w y) ∂μ) x‖ ≤
      120 * C * L^5 := by
  have hp : 0 ≤ L := by linarith
  refine (hj.norm_le hs hk (integrable_const (120*C*L^5)) ?_).trans ?_
  · filter_upwards [h] with w hw
    obtain ⟨hf,hg,hf',hg'⟩ := hw
    refine (norm_iteratedFDeriv_comp_le hf hg (by exact_mod_cast hk) x
      (fun i hi => hf' i (hi.trans hk)) (fun i h1 hi => hg' i h1 (hi.trans hk))).trans ?_
    have ht : (k.factorial:ℝ) ≤ 120 := by
      exact_mod_cast (Nat.factorial_le hk : k.factorial ≤ (5:ℕ).factorial)
    gcongr
  · rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hμ

/-- Loss for absorbing polynomial growth of the chart on a support
whose connected covering count cubed is at least the block side. -/
def loss (p : ℕ) : ℝ :=
  2^p * (2^(4*p+15) * (Nat.factorial (4*p+15):ℝ))

theorem polynomial (p : ℕ) {b d : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d) (h : b ≤ d^3) :
    b^5 * (b*(1+d))^p ≤ loss p * Real.exp (d/2) := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := by linarith
  have hh (m : ℕ) : d^m ≤ (2^m * (m.factorial:ℝ)) * Real.exp (d/2) := by
    have H := Real.pow_div_factorial_le_exp _ (show 0 ≤ d/2 by positivity) m
    calc
      _ = 2^m * ((d/2)^m / (m.factorial:ℝ) * m.factorial) := by
        rw [div_mul_cancel₀ _ (by positivity), div_pow, mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := by
        rw [mul_assoc, mul_comm (m.factorial:ℝ)]
        gcongr
  calc
    _ ≤ (d^3)^5 * (d^3*(2*d))^p := by gcongr; linarith
    _ = 2^p * d^(4*p+15) := by rw [pow_add, pow_mul]; ring
    _ ≤ _ := by unfold loss; rw [mul_assoc]; gcongr; exact hh _

def logPower (b : ℝ) : ℝ := (1 + log b)^4

lemma logPower_one {b : ℝ} (h : 1 ≤ b) : 1 ≤ logPower b :=
  one_le_pow₀ (le_add_of_nonneg_right (log_nonneg h))

theorem logPower_div :
    Tendsto (fun b : ℝ => logPower b / b) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (Real.exp 1)⁻¹ 0 4 (by positivity)
  have hc : Tendsto (fun b : ℝ => Real.exp 1 * b) atTop atTop :=
    tendsto_id.const_mul_atTop (exp_pos _)
  refine (h.comp hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  simp [logPower, log_mul (exp_pos 1).ne' hb.ne']

/-- Local assumptions in distance-weighted coordinates. The chart and
the input function can depend on the noise, including any discrete tree
choice. Only short supports require a reference affine map. -/
def Chart (μ : Measure Ω) (f : Ω → F → ℝ) (g : Ω → E → F) (x : E)
    (C D b : ℝ) (p d : ℕ) : Prop :=
  if (d:ℝ)^3 < b then
    ∃ (t : Set E) (A : E →L[ℝ] F) (δ η : Ω → ℝ),
      Convex ℝ t ∧ 0 ∈ t ∧ x ∈ t ∧ (∀ z ∈ t, ‖z‖ ≤ 1) ∧ ‖A‖ ≤ D / b^2 ∧
      Integrable δ μ ∧ Integrable η μ ∧
      (∫ w, δ w ∂μ) ≤ D / b^5 ∧ (∫ w, η w ∂μ) ≤ D * logPower b / b^3 ∧
      ∀ᵐ w ∂μ, LocalJet (f w) (g w) t A A C (D / b^2) (δ w) (η w)
  else
    ∀ᵐ w ∂μ, PointJet (f w) (g w) x C (D * (b*(1+d))^p)

def coefficient (D : ℝ) (p : ℕ) : ℝ :=
  4*D + 2*D^2 + 120*D^3 + 120*D^5 * loss (p*5)

variable {D : ℝ} {p : ℕ}

section Gauge

open MaxwellAffineGauge MaxwellSmoothedGauge

/-- Sufficient local test for a short label using the actual coordinate
path gauge. The variation of the curl controls the error in replacing
the reference lift by an affine map. -/
theorem Chart.of_patch {ι α : Type*} [DecidableEq ι] [Fintype α] {b d : ℕ}
    (hshort : (d:ℝ)^3 < b) (hμ : μ.real Set.univ ≤ 1)
    {t : Set E} (ht : Convex ℝ t) (h0 : (0:E) ∈ t) (hx : x ∈ t)
    (hr : ∀ z ∈ t, ‖z‖ ≤ 1)
    {X : α → Site ι} {dir : α → ι} {r : α → ℕ} {l : List ι}
    {v : Site ι → ι → (E →L[ℝ] F)} {U K : ℝ}
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hK' : K ≤ b * U)
    (hdir : ∀ a, dir a ∈ l) (hX : ∀ a, Inside (X a) (r a))
    (hu : ∀ a (s : ℕ) y, Inside y s → ‖v y (dir a)‖ ≤ ((b:ℝ) + s)^2 * U)
    (hk : ∀ a y, Inside y b → ∀ i, ‖curvature axis v y i (dir a)‖ ≤ K)
    (hd : ∀ a, r a < b → ∀ y, Inside y (r a) → ∀ i,
      ‖curvature axis v y i (dir a) - curvature axis v 0 i (dir a)‖ ≤ (r a:ℝ) * U)
    (ha : l.length * K ≤ D / (b:ℝ)^2)
    {δ η : Ω → ℝ} (hδ : Integrable δ μ) (hη : Integrable η μ)
    (hd' : (∫ w, δ w ∂μ) ≤ D / (b:ℝ)^5)
    (he : (∫ w, η w ∂μ) + (8 + 2*l.length) * U ≤ D * logPower b / (b:ℝ)^3)
    {f : Ω → (α → F) → ℝ} {g : Ω → E → α → F}
    (h : ∀ᵐ w ∂μ, LocalJet (f w) (g w) t (patch X dir r (affine v l))
      (patch X dir r (field v l b)) C (D / (b:ℝ)^2) (δ w) (η w)) :
    Chart μ f g x C D b p d := by
  obtain ⟨hl, hm⟩ := patch_bounds hU hK hK' hdir hX hu hk hd
  rw [Chart, ite_eq_left hshort]
  refine ⟨t, _, δ, fun w => η w + (8 + 2*l.length) * U, ht, h0, hx, hr, hl.trans ha, hδ,
    hη.add (integrable_const _), hd', ?_, ?_⟩
  · rw [integral_add hη (integrable_const _), integral_const, smul_eq_mul]
    exact (add_le_add_right (mul_le_of_le_one_left (by positivity) hμ) _).trans he
  · filter_upwards [h] with w hw
    obtain ⟨hf,hg,hf0,hf1,hf2,hz,he',rest⟩ := hw
    refine ⟨hf,hg,hf0,hf1,hf2,hz,?_,rest⟩
    refine le_trans ?_ (add_le_add he' hm)
    simpa only [sub_add_sub_cancel] using norm_add_le
      (fderiv ℝ (g w) 0 - patch X dir r (field v l b))
      (patch X dir r (field v l b) - patch X dir r (affine v l))

end Gauge

lemma coefficient_nonneg (hD : 1 ≤ D) (p : ℕ) : 0 ≤ coefficient D p := by
  have : 0 ≤ D := by linarith
  unfold coefficient loss
  positivity

theorem Chart.bound {b : ℝ} {d : ℕ} (H : Chart μ f g x C D b p d) (hD : 1 ≤ D)
    (hb : D ≤ b) (hμ : μ.real Set.univ ≤ 1) (hc : 0 ≤ C)
    (hj : DominatedJets μ (fun w => f w ∘ g w) s 5 B)
    (hs : s ∈ 𝓝 x) (hk : k ≤ 5) :
    b^5 * ‖iteratedFDeriv ℝ k (fun y => ∫ w, f w (g w y) ∂μ) x‖ ≤
      C * coefficient D p * logPower b * Real.exp (d/2) := by
  have hb1 := hD.trans hb
  have hp : 0 < b := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hl := logPower_one hb1
  have hd : 1 ≤ Real.exp (d/2) := one_le_exp (by positivity)
  have hc' := coefficient_nonneg hD p
  have hl' : 0 ≤ loss (p*5) := by unfold loss; positivity
  unfold Chart at H
  split at H
  · obtain ⟨t,A,δ,η,ht,h0,hx,hr,ha,hδ,hη,hd',he,h⟩ := H
    have hL : D / b^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hjet := short (f := f) (g := g) hμ hc hj hs hk ht h0 hx hr A ha hL hδ hη h
    calc
      _ ≤ b^5 * (C * (4 * (D / b^5) + 2 * (D / b^2) * (D * logPower b / b^3) +
          120 * (D / b^2)^3)) := by
        exact mul_le_mul_of_nonneg_left (hjet.trans (by gcongr)) (by positivity)
      _ = C * (4*D + 2*D^2 * logPower b + 120*D^3 / b) := by field_simp
      _ ≤ C * (4*D * logPower b + 2*D^2 * logPower b + 120*D^3 * logPower b) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_mul_of_one_le_right
          (by positivity) hl) le_rfl) ?_) hc
        exact (div_le_self (by positivity) hb1).trans (le_mul_of_one_le_right (by positivity) hl)
      _ ≤ _ := by
        rw [← add_mul, ← add_mul, ← mul_assoc]
        have hl0 := (zero_le_one.trans hl)
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hd)
        unfold coefficient
        gcongr C * ?_ * logPower b
        exact le_add_of_nonneg_right (by positivity)
  · rename_i h
    have hd' : b ≤ (d:ℝ)^3 := le_of_not_gt h
    have hd1 : 1 ≤ (d:ℝ) := by
      cases d
      · norm_num at hd'; linarith
      · simp
    have hL : 1 ≤ D * (b * (1+d))^p :=
      one_le_mul_of_one_le_of_one_le hD
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb1 (by simp)))
    calc
      _ ≤ b^5 * (120*C*(D*(b*(1+d))^p)^5) :=
        mul_le_mul_of_nonneg_left (long (f := f) (g := g) hμ hc hL hj hs hk H) (by positivity)
      _ = C * (120 * D^5) * (b^5 * (b*(1+d))^(p*5)) := by rw [pow_mul]; ring
      _ ≤ C * (120 * D^5) * (loss (p*5) * Real.exp (d/2)) := by
        exact mul_le_mul_of_nonneg_left (polynomial _ hb1 hd1 hd') (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, mul_assoc C]
        have hh : 120 * D^5 * loss (p*5) ≤ coefficient D p :=
          le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh hc).trans
          (le_mul_of_one_le_right (by positivity) hl)) (by positivity)

section Geometry

variable {b r t u j : ℕ} {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] [NeZero b]
    {a : ℝ} {o : Fine b n} {S : Finset (Fine b n)} {T : Finset (Torus n)}

/-- At large block side half of the input exponent is still available
after paying for all the extra reads. -/
theorem projection_half (ha : 0 ≤ a) (hr : 0 < r) (ht : 0 < t)
    (hu : 3*r + u ≤ 2^j * t) (hb : 4*a*(16:ℝ)^j ≤ b)
    (h : T ⊆ S.biUnion (fun x => box u (cell o x))) :
    a * coverSize (box t) T ≤ a * 16^j + (coverSize (box r) S:ℝ) / 2 := by
  have hp : (b:ℝ) > 0 := by exact_mod_cast NeZero.pos b
  have hnat : b * coverSize (box t) T ≤ (b + 2 * coverSize (box r) S) * 16^j :=
    (Nat.mul_le_mul_left b ((covers ht).mono h)).trans
      ((projection o hr ht hu S).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)))
  have hh : (b:ℝ) * coverSize (box t) T ≤
      (b + 2 * (coverSize (box r) S:ℝ)) * 16^j := by exact_mod_cast hnat
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hh ha,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (coverSize (box r) S))]

/-- Pull a uniform rooted bound through the exact block projection.
The hypothesis on all finite parts also covers infinite families. -/
theorem roots {ι : Type*} (root : ι → Fine b n) (o : Fine b n) (y : Torus n)
    (I : Finset ι) (hI : ∀ i ∈ I, cell o (root i) = y)
    (v : ι → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ x J, (∀ i ∈ J, root i = x) → ∑ i ∈ J, v i ≤ R) :
    ∑ i ∈ I, v i ≤ (b:ℝ)^4 * R := by
  let U := univ.filter (fun z : Fine b n => y ∈ box 0 (cell o z))
  have hcard : (U.card:ℝ) ≤ (b:ℝ)^4 := by
    exact_mod_cast (show U.card ≤ b^4 by simpa [U] using incidence o y 0)
  have he (i) (hi : i ∈ I) : root i ∈ U :=
    mem_filter.mpr ⟨mem_univ _, by rw [hI i hi]; exact center _ _⟩
  rw [← sum_fiberwise_of_maps_to he]
  exact (sum_le_sum (fun z _ => h z _ fun _ hi => (mem_filter.mp hi).2)).trans
    (by simpa using mul_le_mul_of_nonneg_right hcard hr)

/-- Explicit gain after summing all fine anchors. The index j bounds
the ratio of the enlarged and outgoing cover radii. -/
def gain (D : ℝ) (p : ℕ) (a : ℝ) (j : ℕ) (b : ℝ) : ℝ :=
  Real.exp (a*16^j) * coefficient D p * (logPower b / b)

theorem eventually_gain (D : ℝ) (p : ℕ) (a : ℝ) (j : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ b : ℕ in atTop, D ≤ b ∧ 4*a*(16:ℝ)^j ≤ b ∧ gain D p a j b < q := by
  have hh : Tendsto (fun b : ℕ => gain D p a j b) atTop (𝓝 0) := by
    simpa [gain, Function.comp_def] using
      (logPower_div.comp tendsto_natCast_atTop_atTop).const_mul
        (Real.exp (a*16^j) * coefficient D p)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and (hh.eventually
      (gt_mem_nhds hq)))

private lemma weight (ha : 0 ≤ a) (hr : 0 < r) (ht : 0 < t)
    (hu : 3*r + u ≤ 2^j * t) (hb : 4*a*(16:ℝ)^j ≤ b)
    (h : T ⊆ S.biUnion (fun x => box u (cell o x))) (hD : 1 ≤ D)
    (hc : 0 ≤ C) {v : ℝ}
    (hv : (b:ℝ)^5 * v ≤
      C * coefficient D p * logPower b * Real.exp ((coverSize (box r) S:ℝ)/2)) :
    (b:ℝ)^4 * (Real.exp (a * coverSize (box t) T) * v) ≤
      gain D p a j b * (Real.exp (coverSize (box r) S) * C) := by
  have hp : (b:ℝ) > 0 := by exact_mod_cast NeZero.pos b
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (NeZero.one_le : 1 ≤ b)
  have hw := projection_half ha hr ht hu hb h
  have hh : Real.exp (a * coverSize (box t) T) *
      Real.exp ((coverSize (box r) S:ℝ)/2) ≤
      Real.exp (a * 16^j) * Real.exp (coverSize (box r) S) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = Real.exp (a * coverSize (box t) T) * ((b:ℝ)^5 * v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = (Real.exp (a * coverSize (box t) T) *
        Real.exp ((coverSize (box r) S:ℝ)/2)) * (C * coefficient D p * logPower b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (mul_nonneg hc (coefficient_nonneg hD _)) (zero_le_one.trans (logPower_one hb')))
    _ = _ := by unfold gain; field_simp

/-- Spatial contraction of the averaged singleton. Each label can be
tested at its own field and derivative order through five. The input
bound R is per fine site, the conclusion is per coarse site. -/
theorem grouped {ι : Type*} (root : ι → Fine b n) (o : Fine b n)
    (X : ι → Finset (Fine b n)) (Y : ι → Finset (Torus n))
    (ha : 0 ≤ a) (hr : 0 < r) (ht : 0 < t) (hu : 3*r + u ≤ 2^j * t)
    (hb : 4*a*(16:ℝ)^j ≤ b) (hD : 1 ≤ D) (hDb : D ≤ b)
    (c : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (y : Torus n) (I : Finset ι) (hI : ∀ i ∈ I, cell o (root i) = y)
    (μ : ι → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (f : ι → Ω → F → ℝ) (g : ι → Ω → E → F) (z : ι → E) (k : ι → ℕ)
    (s : ι → Set E) (B : ι → Ω → ℝ)
    (h : ∀ i ∈ I, Y i ⊆ (X i).biUnion (fun x => box u (cell o x)) ∧
      0 ≤ c i ∧ (μ i).real Set.univ ≤ 1 ∧ s i ∈ 𝓝 (z i) ∧ k i ≤ 5 ∧
      DominatedJets (μ i) (fun w => f i w ∘ g i w) (s i) 5 (B i) ∧
      Chart (μ i) (f i) (g i) (z i) (c i) D b p (coverSize (box r) (X i))) :
    ∑ i ∈ I, Real.exp (a * coverSize (box t) (Y i)) *
      ‖iteratedFDeriv ℝ (k i) (fun v => ∫ w, f i w (g i w v) ∂μ i) (z i)‖ ≤
      gain D p a j b * R := by
  have hp : (b:ℝ) > 0 := by exact_mod_cast NeZero.pos b
  have hgain : 0 ≤ gain D p a j b :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (coefficient_nonneg hD _))
      (div_nonneg (zero_le_one.trans (logPower_one (hD.trans hDb))) hp.le)
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  rw [mul_sum]
  have hw := roots root o y I hI (fun i => Real.exp (coverSize (box r) (X i)) * c i) hR hin
  rw [mul_left_comm _ (gain _ _ _ _ _) R]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hgain)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨he,hc,hμ,hs,hk,hj,hm⟩ := h i hi
  exact weight ha hr ht hu hb he hD hc (hm.bound hD hDb hμ hc hj hs hk)

end Geometry

end Mettapedia.QuantumTheory.YangMills.RegularBlockEstimate
