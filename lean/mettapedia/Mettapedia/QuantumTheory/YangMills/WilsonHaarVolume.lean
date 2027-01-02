import Mettapedia.QuantumTheory.YangMills.RectangularTree
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPrecision
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter

/-!
# Haar volume estimates for a tilted Wilson law

On a torus with V sites the lower comparison uses 3V + 1 independent
link rotations. The upper comparison uses 3V - 3 independent face
variables. Thus at large precision the logarithmic loss from the
four unmatched variables is global.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockIntegration.Thermal (laplace laplace_pos potential_eq scalar_bounds)
open SU2WilsonCoordinates (quaternion_mul scalar_eq_quaternion_re)
open SU2WilsonAveragedCenter (minusOne quaternion_minusOne)
open StrongCouplingCrossing (holonomy)
open SU2WilsonAveragedClassical (kernelCorrection kernelCorrection_eq_neg_log_laplace)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Variation angle square Config log_pair)
open WilsonBlockElimination (partition_pos)

private def flip (U : Fin 4 → SU2) := Function.update U 0 (U 0 * minusOne)

private lemma twist (X U : Fin 4 → SU2) :
    potential (holonomy (X*flip U)) = 2 - potential (holonomy (X*U)) := by
  have hq : SU2WilsonCoordinates.quaternion (holonomy (X*flip U)) =
      -SU2WilsonCoordinates.quaternion (holonomy (X*U)) := by
    have hu : ∀ i : Fin 4, i ≠ 0 → flip U i = U i := fun _ h => Function.update_of_ne h _ _
    have hv : flip U 0 = U 0 * minusOne := Function.update_self _ _ _
    simp only [holonomy,Pi.mul_apply,hv,hu 1 (by decide),hu 2 (by decide),hu 3 (by decide),
      quaternion_mul,quaternion_minusOne,mul_neg,mul_one,neg_mul]
  rw [potential_eq,potential_eq,scalar_eq_quaternion_re,scalar_eq_quaternion_re,
    hq,Quaternion.re_neg]
  ring

lemma reverse_face (X U : Fin 4 → SU2) :
    2 * potential (holonomy U) - potential (holonomy (X*U)) -
      potential (holonomy (X⁻¹*U)) ≤ 8 * ∑ i, potential (X i) := by
  have hh := opposite_face X (flip U)
  have he := twist 1 U
  rw [one_mul,one_mul] at he
  rw [twist,twist,he] at hh
  linarith only [hh]

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

lemma reverse_action (X U : Config n) :
    2 * action (unit n) U - action (unit n) (X*U) - action (unit n) (X⁻¹*U) ≤
      48 * ∑ l, potential (X l) := by
  let e := unit n
  let f (i j : Axis) := if i = j then 0 else linkCost X i + linkCost X j
  have hp (i j : Axis) :
      2 * planeCost e U (i,false) (j,false) - planeCost e (X*U) (i,false) (j,false) -
        planeCost e (X⁻¹*U) (i,false) (j,false) ≤ 16 * f i j := by
    by_cases h : i = j
    · subst j
      simp [plane_zero, f]
    have he (a b) : ∑ x, potential (X (x+e a,b)) = linkCost X b :=
      Equiv.sum_comp (Equiv.addRight (e a)) (fun y => potential (X (y,b)))
    have hc (x : Box n) :
        2 * potential (face e U x (i,false) (j,false)) -
        potential (face e (X*U) x (i,false) (j,false)) -
        potential (face e (X⁻¹*U) x (i,false) (j,false)) ≤
        8 * (potential (X (x,i)) + potential (X (x+e i,j)) +
           potential (X (x+e j,i)) + potential (X (x,j))) := by
      have hh := reverse_face (X ∘ faceLinks e x i j) (U ∘ faceLinks e x i j)
      rw [Fin.sum_univ_four] at hh
      exact hh
    have hh := sum_le_sum (s := univ) (fun x _ => hc x)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,he] at hh
    simp only [f,ite_eq_right h]
    convert! hh using 1
    unfold linkCost
    ring
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hp i j))
  simp only [sum_sub_distrib,←mul_sum,← two_action] at h
  have hf : ∑ i, ∑ j, f i j = 6 * ∑ i, linkCost X i := by
    simp +decide [Axis,Fin.sum_univ_four,f]
    ring
  rw [hf] at h
  have he : ∑ l, potential (X l) = ∑ i, linkCost X i := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [he]
  unfold e at h
  linarith only [h]

lemma angle_sq (x : SU2) : angle x ^ 2 ≤ 8 * potential x := by
  have hh := Real.cos_le_one_sub_mul_cos_sq (x := angle x) (by
    unfold angle
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _)
  rw [angle,cos_arccos (scalar_bounds x).1 (scalar_bounds x).2] at hh
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg Real.pi)
  have ht := mul_le_mul_of_nonneg_right
    (show Real.pi^2 ≤ 16 by nlinarith [Real.pi_le_four,Real.pi_pos])
    (sub_nonneg.mpr (scalar_bounds x).2)
  rw [potential_eq,angle]
  rw [mul_sub,mul_one,← mul_assoc, mul_div_cancel₀ _ (by positivity : Real.pi^2 ≠ 0)] at hp
  linarith


def cost (S : Finset (Tree.Edge n)) (s : ℝ) : C(Config n,ℝ) :=
  ⟨fun X => Real.exp (-s * ∑ l ∈ S, potential (X l)), by fun_prop⟩

theorem integral_cost (S : Finset (Tree.Edge n)) (s : ℝ) :
    (∫ X, cost S s X) = Real.exp (-(#S * kernelCorrection s)) := by
  let f (l : Tree.Edge n) (x : SU2) := if l ∈ S then Real.exp (-s * potential x) else 1
  have he (l) : (∫ x, f l x) = if l ∈ S then laplace s else 1 := by
    by_cases h : l ∈ S <;> simp [f,h,laplace]
  have hc (X : Config n) : cost S s X = ∏ l, f l (X l) := by
    simp only [cost,ContinuousMap.coe_mk,mul_sum,exp_sum,f,← prod_filter]
    simp
  simp_rw [hc]
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
  simp_rw [he]
  rw [← prod_filter, show univ.filter (fun l => l ∈ S) = S by ext; simp,prod_const,
    kernelCorrection_eq_neg_log_laplace,mul_neg,neg_neg,exp_nat_mul,exp_log (laplace_pos s)]

theorem upper (n : Axis → ℕ) [∀ i, NeZero (n i)] {s : ℝ} (hs : 0 ≤ s) :
    (∫ U, wilson (unit n) s U) ≤ Real.exp (-((3 * (Fintype.card (Box n) - 1) : ℕ) *
      kernelCorrection s)) := by
  let F := cost (Tree.selected n) s
  have hm : MeasurePreserving Tree.coordinates (volume : Measure (Config n)) volume :=
    Tree.haar volume
  have he := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable F.continuous.stronglyMeasurable
  rw [hm.map_eq] at he
  rw [← Tree.selected_card, ← integral_cost, he]
  have hc : Continuous (Tree.coordinates (n := n) (G := SU2)) := by
    apply continuous_pi
    intro l
    unfold Tree.coordinates Tree.around
    split <;> fun_prop
  refine integral_mono (integrable_continuous_fun _ (wilson (unit n) s).continuous)
    (integrable_continuous_fun _ (F.continuous.comp hc)) (fun U => ?_)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Tree.subset_action U) (neg_nonpos.mpr hs))


def tilt (W : C(Config n,ℝ)) (h : ℝ) : C(Config n,ℝ) :=
  W * wilson (unit n) (-h)

lemma tilt_apply (W : C(Config n,ℝ)) (h : ℝ) (U) :
    tilt W h U = W U * Real.exp (h * action (unit n) U) := by
  simp [tilt,wilson]

variable {W : C(Config n,ℝ)} {h K : ℝ}

lemma tilt_pos (hw : ∀ U, 0 < W U) (h : ℝ) (U) : 0 < tilt W h U := by
  rw [tilt_apply]
  exact mul_pos (hw U) (exp_pos _)

theorem tilted_pair (hw : ∀ U, 0 < W U) (hk : 0 ≤ K) (hp : Variation univ W K)
    (hh : 0 ≤ h) (X U : Config n) :
    2*log (tilt W h U) - log (tilt W h (X*U)) - log (tilt W h (X⁻¹*U)) ≤
      2 * (4*K+24*h) * ∑ l, potential (X l) := by
  have ha := sum_le_sum (s := univ) (fun l _ => angle_sq (X l))
  rw [← mul_sum] at ha
  have hb := hp X (by simp) U
  unfold square at hb
  simp only [tilt_apply,log_mul (hw _).ne' (exp_pos _).ne',log_exp]
  linarith only [hb,mul_le_mul_of_nonneg_left ha hk,
    mul_le_mul_of_nonneg_left (reverse_action X U) hh]

def Invariant (W : C(Config n,ℝ)) :=
  ∀ g U, W (CenteredWords.gauge (unit n) g U) = W U

theorem chart_integral (hg : Invariant W) (U : Config n) :
    (∫ X : Config n, W (Tree.vary X U)) = ∫ V, W V := by
  have hm : MeasurePreserving
      (fun X => CenteredWords.gauge (unit n) (Tree.frame X) (Tree.vary X U))
      (volume : Measure (Config n)) volume := Tree.chart volume U
  have he := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable
    W.continuous.stronglyMeasurable
  simp_rw [hm.map_eq,hg _ _] at he
  exact he.symm

theorem lower (hw : ∀ U, 0 < W U) (hg : Invariant W) (hk : 0 ≤ K)
    (hp : Variation univ W K) (hh : 0 ≤ h) (U : Config n) :
    log (tilt W h U) ≤ log (∫ V, tilt W h V) +
      (3*(Fintype.card (Box n) : ℝ) + 1) * kernelCorrection (4*K+24*h) := by
  let F := cost (Tree.tree n)ᶜ (4*K+24*h)
  have hv : Continuous (fun X : Config n => Tree.vary X U) := by
    apply continuous_pi
    intro l
    by_cases h : l ∈ Tree.tree n
    · simp only [Tree.vary, h, ↓reduceIte]
      exact continuous_const
    · simp only [Tree.vary, h, ↓reduceIte]
      exact (continuous_apply l).mul continuous_const
  let G : C(Config n,ℝ) := ⟨fun X => tilt W h (Tree.vary X U), by
    have hc := (tilt W h).continuous.comp hv
    simpa only [Function.comp_def] using! hc⟩
  let H : C(Config n,ℝ) := ⟨fun X => G X⁻¹,by fun_prop⟩
  have hi : (∫ X, H X) = ∫ X, G X := by
    have hm := integral_map_of_stronglyMeasurable (μ := volume) (Exterior.preserving_inv n).measurable
      G.continuous.stronglyMeasurable
    rw [(Exterior.preserving_inv n).map_eq] at hm
    exact hm.symm
  have ht : Invariant (tilt W h) := by
    intro g V
    rw [tilt_apply, tilt_apply,hg _ _,action_gauge]
  have hb : ∀ X, 2 * log (F X) - log (G X) - log (H X) ≤ -2 * log (tilt W h U) := by
    intro X
    let Y : Config n := fun l => if l ∈ Tree.tree n then 1 else X l
    have hy : ∑ l, potential (Y l) = ∑ l ∈ (Tree.tree n)ᶜ, potential (X l) := by
      have hz : potential (1:SU2) = 0 := by
        simp [potential_eq,scalar_eq_quaternion_re]
      rw [← show univ.filter (fun l => l ∉ Tree.tree n) = (Tree.tree n)ᶜ by ext; simp, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ Tree.tree n <;> simp [Y,hl,hz]
    have he : Y * U = Tree.vary X U := by
      funext l
      by_cases hl : l ∈ Tree.tree n <;> simp [Y,hl,Tree.vary]
    have he' : Y⁻¹ * U = Tree.vary X⁻¹ U := by
      funext l
      by_cases hl : l ∈ Tree.tree n <;> simp [Y,hl,Tree.vary]
    have hq := tilted_pair hw hk hp hh Y U
    rw [hy,he,he'] at hq
    simp only [F,cost,G,H,ContinuousMap.coe_mk,log_exp]
    linarith only [hq]
  have ho := log_pair F G H (fun x => exp_pos _) (fun x => tilt_pos hw h (Tree.vary x U))
    (fun x => tilt_pos hw h (Tree.vary x⁻¹ U)) hb
  rw [hi,show (∫ X, G X) = _ from chart_integral ht U,
    show (∫ X, F X) = _ from integral_cost _ _, log_exp,Tree.free_card] at ho
  push_cast at ho
  linarith only [ho]


end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
