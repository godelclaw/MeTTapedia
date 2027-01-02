import Mettapedia.QuantumTheory.YangMills.CenteredStarLifetime
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Gauge-invariant interior densities from one actual smoothing step

Average the density of a draw at a specified input over the gauges
of the output region. This preserves all invariant readings and
the normalized link peak bound. The input need only be specified
on the support read by the interior links.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedKernel (rho_pos)
open Mettapedia.ProbabilityTheory.ConditionalMoments (continuous_integral_compact)
open Mettapedia.ProbabilityTheory.BoundaryPropagation
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonPinnedIntegral (pin pinMap)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def middle (P : Set (Box n)) (g : Box n → SU2) (x : Box n) :=
  if x ∈ P then g x else 1

omit [∀ i, NeZero (n i)] in
theorem middle_out (P : Set (Box n)) (g : Box n → SU2) : ∀ x ∉ P, middle P g x = 1 :=
  fun _ hx => ite_eq_right hx

omit [∀ i, NeZero (n i)] in
theorem middle_mul {P : Set (Box n)} (g : Box n → SU2) {h : Box n → SU2}
    (hh : ∀ x ∉ P, h x = 1) (V : Config n) :
    gauge (unit n) (middle P g) (gauge (unit n) h V) =
      gauge (unit n) (middle P (g*h)) V := by
  have he : middle P (g*h) = middle P g * h := by
    funext x
    by_cases hx : x ∈ P <;> simp [middle,hx,hh]
  rw [he]
  funext l
  simp [CenteredWords.gauge,mul_assoc]

variable (P : Set (Box n)) (s : ℝ) (U : Config (dilate k n))

def rotate (V : Config n) (g : Box n → SU2) :=
  restricted k n (fun _ => s) (kept P)ᶜ (gauge (unit n) (middle P g) V,U)

theorem continuous_rotate :
    Continuous (fun z : Config n × (Box n → SU2) => rotate P s U z.1 z.2) := by
  unfold rotate
  apply Continuous.comp (restricted k n (fun _ => s) (kept P)ᶜ).continuous
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro l
  change Continuous (fun p : Config n × (Box n → SU2) =>
    middle P p.2 l.1 * p.1 l * (middle P p.2 (l.1+unit n l.2))⁻¹)
  have hg (x : Box n) : Continuous (fun z : Config n × (Box n → SU2) => middle P z.2 x) := by
    unfold middle
    split_ifs
    · exact (continuous_apply x).comp continuous_snd
    · exact continuous_const
  have hv : Continuous (fun z : Config n × (Box n → SU2) => z.1 l) :=
    (continuous_apply l).comp continuous_fst
  have h := ((hg l.1).mul hv).mul (hg (l.1 + unit n l.2)).inv
  exact h

def smooth : C(Config n,ℝ) :=
  ⟨fun V => ∫ g, rotate P s U V g,
    by
      have h := continuous_integral_compact volume _ (continuous_rotate P s U)
      exact h⟩

theorem smooth_pos (V : Config n) : 0 < smooth P s U V := by
  have hc : Continuous (rotate P s U V) :=
    (continuous_rotate P s U).comp (f := fun h : Box n → SU2 => (V,h)) (by fun_prop)
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
    (integrable_continuous_fun _ hc) (fun _ => (restrict_pos ..).le) (restrict_pos ..).ne'

theorem smooth_orbit {V W : Config n} (h : orbit P V W) :
    smooth P s U V = smooth P s U W := by
  obtain ⟨g,hg,rfl⟩ := h
  have hh := integral_mul_right_eq_self (μ := (volume : Measure (Box n → SU2)))
    (rotate P s U V) g
  simp only [smooth,ContinuousMap.coe_mk,rotate,middle_mul _ hg]
  exact hh.symm

theorem smooth_peak {s : ℝ} (hs : 0 ≤ s) (V : Config n) :
    smooth P s U V ≤ Real.exp (#((kept P)ᶜ) * (2+3/2*log (1+s))) := by
  let c := Real.exp (#((kept P)ᶜ) * (2+3/2*log (1+s)))
  have he : (∫ _ : Box n → SU2, c) = c := by simp
  have hc : Continuous (rotate P s U V) :=
    (continuous_rotate P s U).comp (f := fun h : Box n → SU2 => (V,h)) (by fun_prop)
  refine le_trans (integral_mono (integrable_continuous_fun _ hc) (integrable_const _) ?_) he.le
  intro g
  unfold c rotate
  rw [Real.exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => (rho_pos ..).le)
    (fun _ _ => (peak_bound hs (norm_mean_le ..) _).trans (exp_le_exp.mpr (logarithmic hs)))

/-- No change to a gauge-invariant test after the output exterior is
pinned. The density is integrated against unrestricted product Haar. -/
theorem smooth_integral (v : Config n) {f : Config n → ℝ} (hf : Test (orbit P) f) :
    (∫ V, smooth P s U V * f (pin (kept P) v V)) =
      (draw k (fun _ => s) P v).pull f U := by
  let F (V : Config n) := f (pin (kept P) v V)
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  have hm : Measurable F := hf.measurable.comp hc.measurable
  have he (g : Box n → SU2) :
      (∫ V, rotate P s U V g * F V) = (draw k (fun _ => s) P v).pull f U := by
    let a := middle P g
    let w (V : Config n) := restricted k n (fun _ => s) (kept P)ᶜ (V,U) * F V
    have hw : Measurable w := Measurable.mul
      ((restricted k n (fun _ => s) (kept P)ᶜ).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)) hm
    have ha := gauge_preserving a
    have hi := integral_map_of_stronglyMeasurable (μ := volume) ha.measurable hw.stronglyMeasurable
    rw [ha.map_eq] at hi
    have hh (V : Config n) : F (gauge (unit n) a V) = F V := by
      unfold F
      rw [gauge_out (middle_out P g)]
      exact (hf.invariant _ _ ⟨_,middle_out P g,rfl⟩).symm
    simp only [w,hh] at hi
    exact hi.symm
  have hi : Integrable (fun z : Config n × (Box n → SU2) => rotate P s U z.1 z.2 * F z.1)
      ((volume : Measure (Config n)).prod volume) := by
    apply (integrable_continuous_fun _ (continuous_rotate P s U)).mono
    · exact ((continuous_rotate P s U).measurable.mul (hm.comp measurable_fst)).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    dsimp
    rw [abs_mul, abs_of_nonneg (show 0 ≤ F z.1 from hf.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.le _)
  change (∫ V, (∫ g, rotate P s U V g) * F V) = _
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  simp_rw [he,integral_const,probReal_univ,one_smul]

theorem smooth_one : (∫ V, smooth P s U V) = 1 := by
  have he := smooth_integral P s U 1 (f := fun _ => 1)
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ _ => rfl⟩
  simp only [Draw.pull,mul_one,Draw.one] at he
  exact he

theorem smooth_pin (v V : Config n) : smooth P s U (pin (kept P) v V) = smooth P s U V := by
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  apply prod_congr rfl
  intro l hl
  simp only [CenteredWords.gauge,pin,ite_eq_right (mem_compl.mp hl)]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors Exterior
open WilsonPinnedIntegral (pin)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def seed (b : Pattern) (k R : ℕ) (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :=
  smooth (k := k) (region R (0 : Box n)) (4*β) (model b _)

/-- Start from a strictly positive continuous invariant probability
density with the peak bound of one normalized draw. -/
theorem from_seed (b : Pattern) (R : ℕ) (hn : ∀ i, 2 ≤ n i)
    (hk : 1 ≤ k) {β δ : ℝ} (hb : 0 ≤ β) (j : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (ht : 1 ≤ β*δ^2/(4096*(amp k^(j+1))^2)) :
    (∫ U, seed b k R β (levels k n j) U *
      failure b δ k R β n j (pin (kept (region R 0)) 1 U)) ≤
      2 * size R * Real.exp (3/2*log 2 - β*δ^2/(4096*(amp k^(j+1))^2)) := by
  unfold seed
  rw [smooth_integral _ _ _ _ (failure_test b δ k R β j)]
  have he := from_model b δ R hn hk hb (j+1) hd hd' ht
  rw [failure] at he
  unfold observe at he
  split at he
  · exact he
  next h =>
    exfalso
    apply h
    intro i l hi
    rw [model_front (levels_ge hn k (j+1)) hi,sub_self,abs_zero]
    exact hd.le

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
