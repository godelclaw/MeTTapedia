import Mettapedia.QuantumTheory.YangMills.WilsonAffineReadout
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution

/-!
# Kinetic coefficient for the centered Wilson evolution

The input to the final conditional law is the actual density from all
previous steps. The block radius and kernel parameter may vary at each
step. At the final identity output two contact observables suffice to
measure the coefficient, including the normalization of every kernel.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset Filter Topology
open scoped RealInnerProductSpace Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredWilsonKinetic

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates CenteredWords SU2CenteredBlock
open WilsonGeneratedKinetic (mixed coefficient tilt unitI unitJ angle_pair rho_factor
  gauge_neg_x gauge_neg_y contact mixed_log background)
open WilsonBlockElimination (covariance)
open WilsonAffineReadout (Grid)
open StrongCouplingCrossing (Link)
open SU2WilsonAveragedKernel (pairing rho)

abbrev side (n : ℕ) := fun _ : Fin 4 => n + 3
abbrev Input (n k : ℕ) := Field (Box (dilate k (side n))) SU2

variable (n k : ℕ) (s : ℝ)

/-- The last link scores, as functions of the full preceding field. -/
def mark (i : Fin 4) (q : ℍ) : C(Input n k, ℝ) :=
  ⟨fun U => ∑ l : Link 4 n, if l.2 = i then s * ⟪q,(rectangle k (side n)).center U l⟫ else 0,
    by
      apply continuous_finsetSum
      intro l _
      split
      · exact continuous_const.mul (continuous_const.inner (continuous_mean ..))
      · exact continuous_const⟩

def horizontal (x : ℝ) := tilt (mark n k s 0 1) (mark n k s 0 unitI) x
def vertical (y : ℝ) := tilt (mark n k s 1 1) (mark n k s 1 unitJ) y

def first := contact (mark n k s 0 1) (mark n k s 0 unitI)
def second := contact (mark n k s 1 1) (mark n k s 1 unitJ)

theorem factor (x y : ℝ) (U : Input n k) :
    (rectangle k (side n)).density s (background n x y,U) =
      (rectangle k (side n)).density s (1,U) * vertical n k s y U * horizontal n k s x U := by
  let M := (rectangle k (side n)).center U
  have he : ∑ l : Link 4 n, s * (pairing (background n x y l) (M l) - pairing 1 (M l)) =
      ((Real.cos y - 1) * mark n k s 1 1 U + Real.sin y * mark n k s 1 unitJ U) +
      ((Real.cos x - 1) * mark n k s 0 1 U + Real.sin x * mark n k s 0 unitI U) := by
    simp only [mark,ContinuousMap.coe_mk,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [angle_pair]
    unfold M
    split_ifs <;> ring
  change (∏ l : Link 4 n, rho s (M l) (background n x y l)) =
    (∏ l : Link 4 n, rho s (M l) 1) *
      Real.exp ((Real.cos y - 1)*mark n k s 1 1 U + Real.sin y*mark n k s 1 unitJ U) *
      Real.exp ((Real.cos x - 1)*mark n k s 0 1 U + Real.sin x*mark n k s 0 unitI U)
  rw [mul_assoc, ← Real.exp_add, ← he, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => rho_factor _ _ _

variable (β : ℝ) (r : Schedule)

def incoming := evolve β (dilate k (side n)) r

def atOne : C(Input n k, ℝ) :=
  ⟨fun U => incoming n k β r U * (rectangle k (side n)).density s (1,U),
    (incoming n k β r).continuous.mul
      (((rectangle k (side n)).density s).continuous.comp
        (continuous_const.prodMk continuous_id))⟩

theorem atOne_pos (U : Input n k) : 0 < atOne n k s β r U :=
  mul_pos (evolve_pos β _ r U) ((rectangle k (side n)).density_pos s _)

theorem at_angles (x y : ℝ) :
    evolve β (side n) ((k,s)::r) (background n x y) =
      ∫ U, atOne n k s β r U * vertical n k s y U * horizontal n k s x U := by
  rw [evolve]
  change (∫ U, incoming n k β r U * (rectangle k (side n)).density s (background n x y,U)) = _
  apply integral_congr_ae
  filter_upwards with U
  simp only [factor,atOne,ContinuousMap.coe_mk,mul_assoc]

theorem gauge_invariant (g : Grid n → SU2) (V : Field (Grid n) SU2) :
    evolve β (side n) r (WilsonDyadicGeometry.gaugeAct g V) = evolve β (side n) r V := by
  exact evolve_gauge β (side n) r g V

theorem covariance_formula :
    coefficient n (evolve β (side n) ((k,s)::r)) =
      -covariance volume (atOne n k s β r) (first n k s) (second n k s) /
        (8*(n+3:ℝ)^4) := by
  let Z (x y : ℝ) := evolve β (side n) ((k,s)::r) (background n x y)
  have hx (x y : ℝ) : Z (-x) y = Z x y := by
    unfold Z
    rw [← gauge_neg_x,gauge_invariant]
  have hy (y : ℝ) : Z 0 (-y) = Z 0 y := by
    unfold Z
    rw [← gauge_neg_y,gauge_invariant]
  exact congrArg (fun z : ℝ => -z/(8*(n+3:ℝ)^4))
    (mixed_log volume (atOne n k s β r) (mark n k s 0 1) (mark n k s 0 unitI)
      (mark n k s 1 1) (mark n k s 1 unitJ) (atOne_pos n k s β r) Z
      (at_angles n k s β r) hx hy)


theorem bare :
    coefficient n (evolve β (side n) []) = β := by
  apply WilsonGeneratedKinetic.bare
  intro U
  rw [← cube_action]
  rfl

/-- A measurement at the final scale. This is β itself for an
empty schedule. Otherwise it only uses the two final contacts. -/
def measured (β : ℝ) : Schedule → ℕ → ℝ
  | [], _ => β
  | (k,s)::r, n =>
    -covariance volume (atOne n k s β r) (first n k s) (second n k s) / (8*(n+3:ℝ)^4)

theorem measured_eq : measured β r n = coefficient n (evolve β (side n) r) := by
  cases r with
  | nil => exact (bare _ _).symm
  | cons p r =>
    obtain ⟨k,s⟩ := p
    exact (covariance_formula ..).symm

open WilsonAffineReadout (PairFn pair_fourth predicted readout)
open WilsonGuardedExtraction (Config Budget)
open WilsonAffineExtraction (torus)
open WilsonCurvatureChart (angle)

def intensive (f : PairFn) := -mixed (fun x y => f (x,y)) / 8

theorem intensive_rescale (f : PairFn) (hf : ContDiff ℝ 4 f) (c : ℝ) :
    intensive (fun z => (n+3:ℝ)^4 * f z + c) = (n+3:ℝ)^4 * intensive f := by
  let u := (n+3:ℝ)^4
  let h : PairFn := fun _ => c
  have hh : ContDiff ℝ 4 h := contDiff_const
  have hu : ContDiff ℝ 4 (u • f) := hf.const_smul u
  change -mixed (fun x y => (u • f + h) (x,y)) / 8 = u * intensive f
  rw [pair_fourth (u • f + h) (hu.add hh),
    iteratedFDeriv_add_apply hu.contDiffAt hh.contDiffAt,
    iteratedFDeriv_const_smul_apply hf.contDiffAt,
    show iteratedFDeriv ℝ 4 h = 0 from iteratedFDeriv_const_of_ne (by decide) _,
    intensive,pair_fourth f hf]
  simp
  ring

/-- Common regular part per site and arbitrary additive vacuum.
The remaining terms may wrap and retain constants. Their supports
enter through the anchored price and the individual lower weights. -/
def Comparison (n : ℕ) (W : C(Config (Link 4 n),ℝ)) (f : PairFn) (R t d : ℝ) : Prop :=
  ∃ (ι : Type) (_I : Fintype ι) (o : ι → Grid n)
      (H : ι → Config (Link 4 n) → ℝ) (D : ι → Set (Config (Link 4 n)))
      (w C : ι → ℝ) (c : ℝ),
    (∀ i, 1 ∈ D i) ∧ (∀ i, ContDiff ℝ 4 (H i ∘ angle ((torus (o i)).weight t))) ∧
    (∀ i, Budget (torus (o i)) t (D i) (H i) (C i)) ∧ (∀ i, Real.exp d ≤ w i) ∧
    (∀ z J, (∀ i ∈ J, o i = z) → ∑ i ∈ J, w i * C i ≤ R) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, Real.log (W (background n z.1 z.2)) =
      (n+3:ℝ)^4 * f z + c - ∑ i, H i (background n z.1 z.2)

variable {n β r}

theorem error {f : PairFn} {R t d : ℝ}
    (ht : 0 < t) (hf : ContDiff ℝ 4 f) (h : Comparison n (evolve β (side n) r) f R t d) :
    |measured β r n - intensive f| ≤ R * Real.exp (-d) / (8*t^4) := by
  obtain ⟨ι,I,o,H,D,w,C,c,h1,hh,hb,hw,hc,he⟩ := h
  let F : PairFn := fun z => (n+3:ℝ)^4 * f z + c
  have hF : ContDiff ℝ 4 F := (contDiff_const.mul hf).add contDiff_const
  have heq : predicted n F (fun _ => false) o t H = intensive f := by
    have hu : intensive F = (n+3:ℝ)^4 * intensive f := intensive_rescale n _ hf c
    rw [predicted]
    simp only [Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
    rw [← div_div,show -mixed (fun x y => F (x,y)) / 8 = _ from hu]
    field_simp
  rw [measured_eq,← heq]
  exact readout _ F _ o H D w C ht h1 hF hh (by simp) hb
    (fun _ => (Real.exp_pos _).le.trans (hw _)) (fun i _ => hw i) hc he


/-- The measured covariance has a thermodynamic limit if the log
germs agree modulo terms with a linearly growing lower bound on log
weight. The common per-site germ can change with the comparison size.
No agreement of the vacuum terms or convergence of individual labels
is needed. -/
theorem thermodynamic {R t a : ℝ} (ht : 0 < t) (ha : 0 < a) {N : ℕ}
    (h : ∀ L ≥ N, ∃ f : PairFn, ContDiff ℝ 4 f ∧
      ∀ n : ℕ, L ≤ n+3 → Comparison n (evolve β (side n) r) f R t (a*L)) :
    ∃ B, Tendsto (measured β r) atTop (𝓝 B) ∧
      (∀ n : ℕ, N ≤ n+3 → |measured β r n - B| ≤
        2 * (R * Real.exp (-(a*(n+3:ℝ))) / (8*t^4))) ∧
      ∀ (f : PairFn) (d : ℝ), ContDiff ℝ 4 f →
        (∀ᶠ n in atTop, Comparison n (evolve β (side n) r) f R t d) →
          |B - intensive f| ≤ R * Real.exp (-d) / (8*t^4) := by
  let e (L : ℕ) := 2 * (R * Real.exp (-(a*L)) / (8*t^4))
  have hd (L : ℕ) (hL : N ≤ L) (n m : ℕ) (hn : L ≤ n+3) (hm : L ≤ m+3) :
      dist (measured β r n) (measured β r m) ≤ e L := by
    obtain ⟨f,hf,hc⟩ := h L hL
    refine (dist_triangle_right _ _ (intensive f)).trans ?_
    unfold e
    rw [Real.dist_eq,Real.dist_eq,two_mul]
    exact add_le_add (error ht hf (hc n hn)) (error ht hf (hc m hm))
  have h0 : Tendsto e atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha))
    simpa [e,Function.comp_def] using (((hh.const_mul R).div_const (8*t^4)).const_mul (2:ℝ))
  have hC : CauchySeq (measured β r) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨L,hL,hb⟩ := ((eventually_ge_atTop N).and (h0.eventually (gt_mem_nhds hε))).exists
    exact ⟨L,fun n hn m hm => (hd L hL n m (by omega) (by omega)).trans_lt hb⟩
  obtain ⟨B,hB⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨B,hB,?_,?_⟩
  · intro n hn
    rw [← Real.dist_eq]
    have hh : ∀ᶠ m : ℕ in atTop, dist (measured β r n) (measured β r m) ≤ e (n+3) :=
      (eventually_ge_atTop n).mono fun m hm => hd (n+3) hn n m le_rfl (by omega)
    simpa [e] using le_of_tendsto (tendsto_const_nhds.dist hB) hh
  · intro f d hf hc
    exact le_of_tendsto ((hB.sub_const (intensive f)).abs) (hc.mono fun _ he => error ht hf he)

end Mettapedia.QuantumTheory.YangMills.CenteredWilsonKinetic
