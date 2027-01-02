import Mettapedia.QuantumTheory.YangMills.WilsonObservationEntropy
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonMoments

/-!
# Curvature penalties for observations under the generated Wilson laws

A local exponential moment pays for both a pointwise test and the
entropy of the remaining observed edges in a forest gauge.
The observed links need not determine the test energy.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonBlockElimination
open SU2CenteredBlock.Tree (Edge)
open Wall (Config)
open CenteredTileBound (front curve gap)
open CenteredTileBound.Exchange
open WilsonBianchi (potential_conjugate)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {W : C(Config n,ℝ)} {z t β γ C c : ℝ} {S T : Finset (Edge n)} {k : ℕ}

theorem reverse_patch (H : Finset (Box n)) (X U : Config n) :
    2 * faces U H 2 - faces (X*U) H 2 - faces (X⁻¹*U) H 2 ≤
      192 * ∑ l, potential (X l) := by
  let e := unit n
  let f (i j : Axis) := if i = j then 0 else linkCost X i + linkCost X j
  have hp (i j : Axis) :
      2 * (∑ x ∈ H, (front U x i j)^2) - (∑ x ∈ H, (front (X*U) x i j)^2) -
        (∑ x ∈ H, (front (X⁻¹*U) x i j)^2) ≤ 32 * f i j := by
    by_cases h : i = j
    · subst j
      have he (V : Config n) (x : Box n) :
          face (unit n) V x (i,false) (i,false) = 1 := by unfold face; group
      simp [front,curve,he,gap,f]
    let d (x : Box n) := potential (X (x,i)) + potential (X (x+e i,j)) +
           potential (X (x+e j,i)) + potential (X (x,j))
    have hc (x : Box n) :
        2 * (front U x i j)^2 - (front (X*U) x i j)^2 - (front (X⁻¹*U) x i j)^2 ≤
          16 * d x := by
      have hh := reverse_face (X ∘ faceLinks e x i j) (U ∘ faceLinks e x i j)
      rw [Fin.sum_univ_four] at hh
      rw [face_square,face_square,face_square]
      convert! mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ) by norm_num) using 1
      · rw [mul_sub,mul_sub]
        rfl
      · rw [← mul_assoc]
        norm_num
        rfl
    have hh := sum_le_sum (s := H) (fun x _ => hc x)
    simp only [sum_sub_distrib,←mul_sum] at hh
    have hn (l) := (potential_bounds (X l)).1
    have hd : ∑ x ∈ H, d x ≤ ∑ x, d x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ H) fun x _ _ => by
        dsimp [d]
        exact add_nonneg (add_nonneg (add_nonneg (hn _) (hn _)) (hn _)) (hn _)
    have he (a b) : ∑ x, potential (X (x+e a,b)) = linkCost X b :=
      Equiv.sum_comp (Equiv.addRight (e a)) (fun y => potential (X (y,b)))
    refine hh.trans ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq ?_)
    simp only [d,sum_add_distrib,he,f,ite_eq_right h]
    unfold linkCost
    ring
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hp i j))
  simp only [sum_sub_distrib,←mul_sum] at hh
  have hf : ∑ i, ∑ j, f i j = 6 * ∑ i, linkCost X i := by
    simp +decide [Axis,Fin.sum_univ_four,f]
    ring
  have he : ∑ l, potential (X l) = ∑ i, linkCost X i := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [hf] at hh
  rw [he,faces,faces,faces]
  linarith only [hh]

theorem PairBound.mono (hp : PairBound W z) (hu : z ≤ t) : PairBound W t :=
  fun X U => (hp X U).trans (mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun _ _ => (potential_bounds _).1))

def patch (H : Finset (Box n)) : C(Config n,ℝ) :=
  ⟨fun U => faces U H 2, by unfold faces; fun_prop⟩

omit [∀ i, NeZero (n i)] in
theorem patch_invariant (H : Finset (Box n)) : Invariant (patch H) := by
  intro g U
  simp only [patch, ContinuousMap.coe_mk,local_action,face_gauge,potential_conjugate]

def patchTilt (H : Finset (Box n)) (W : C(Config n,ℝ)) (t : ℝ) : C(Config n,ℝ) :=
  ⟨fun U => W U * Real.exp (t * patch H U), by fun_prop⟩

theorem patch_pair (H : Finset (Box n)) (hw : ∀ U, 0 < W U) (hp : PairBound W z)
    (ht : 0 ≤ t) : PairBound (patchTilt H W t) (z+96*t) := by
  intro X U
  simp only [patchTilt, patch, ContinuousMap.coe_mk,
    log_mul (hw _).ne' (exp_pos _).ne', log_exp]
  linarith only [hp X U,mul_le_mul_of_nonneg_left (reverse_patch H X U) ht]

private theorem mean_bound (H : Finset (Box n)) (hw : ∀ U, 0 < W U)
    (hm : (∫ U, patchTilt H W t U) ≤ Real.exp c * ∫ V, W V) :
    t * ((∫ U, W U * patch H U)/(∫ V, W V)) ≤ c := by
  let F := patch H
  let Z := patchTilt H W t
  have ha (U : Config n) : t*(W U * F U) + (1-c) * W U ≤ Real.exp (-c) * Z U := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * F U - c)) (hw U).le
    rw [sub_eq_add_neg, exp_add] at hh
    change _ ≤ Real.exp (-c) * (W U * Real.exp (t * F U))
    linarith only [hh]
  have hi := integrable_continuous_fun volume W.continuous
  have hj := integrable_continuous_fun volume (W.continuous.mul F.continuous)
  have hk := integrable_continuous_fun volume Z.continuous
  have hb := integral_mono ((hj.const_mul t).add (hi.const_mul (1-c))) (hk.const_mul (Real.exp (-c))) ha
  simp only [Pi.add_apply] at hb
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at hb
  simp only [Pi.mul_apply] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [← mul_assoc,←exp_add,neg_add_cancel,exp_zero] at hh
  rw [←mul_div_assoc, div_le_iff₀ (partition_pos volume _ hw)]
  change t * (∫ U, W U * F U) ≤ _
  linarith only [hh]

theorem patch_comparison (H : Finset (Box n))
    (hf : CanFix S) (hg : Invariant W) (hw : ∀ U, 0 < W U)
    (hp : PairBound W z) (hz : 0 ≤ z) (hs : S ⊆ T)
    (ht : 0 < t) (hC : 0 ≤ C)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ C * faces V H 2)
    (hm : (∫ U, patchTilt H W t U) ≤ Real.exp c * ∫ V, W V)
    (U : Config n) {e : ℝ} (he : ∀ X : Config n, (∀ l ∈ T, X l = U l) → e ≤ faces X H 2) :
    log (partialMass T W U) - log (partialMass T W 1) + t*e ≤
      (1+4*(z+96*t)*C/t)*c := by
  let D := (ContinuousMap.const (Config n) C) * patch H
  let Z := patchTilt H W t
  have hi : Invariant D := fun g X => congrArg (C * ·) (patch_invariant H g X)
  have hj : Invariant Z := by
    intro g X
    simp only [Z,patchTilt,ContinuousMap.coe_mk,hg g X,patch_invariant H g X]
  have hv : ∀ X, 0 < Z X := fun X => mul_pos (hw X) (exp_pos _)
  have hx : log (∫ U, Z U) - log (∫ V, W V) ≤ c := by
    have hl := log_le_log (partition_pos volume Z hv) hm
    rw [log_mul (exp_pos _).ne' (partition_pos volume _ hw).ne',log_exp] at hl
    linarith only [hl]
  have hh := local_source hf hg hw (hp.mono (show z ≤ z+96*t by linarith)) (by positivity)
    hs D hi hD hj hv (patch_pair H hw hp ht.le) U (e := t*e) (fun X h =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (he X h) ht.le)) (hw X).le)
  have heq : (∫ U, W U * D U) = C * ∫ U, W U * patch H U := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => mul_left_comm _ _ _)
  rw [heq,mul_div_assoc] at hh
  have ha := mul_le_mul_of_nonneg_left
    ((le_div_iff₀' ht).mpr (mean_bound H hw hm)) (show 0 ≤ 4*(z+96*t)*C by positivity)
  exact hh.trans ((add_le_add hx
    ((le_of_eq (mul_assoc _ _ _).symm).trans ha)).trans_eq (by ring))


/-- Only the newest precision enters the rotation comparison. -/
def precisionPatchPrice (β : ℝ) : List ℝ → ℝ
  | [] => 24*β
  | s :: _ => 4*s

theorem evolved_pair (k : ℕ) (r : List ℝ) (hz : 0 ≤ precisionPatchPrice β r) :
    PairBound (evolve β n (schedule k r)) (precisionPatchPrice β r) := by
  cases r with
  | nil =>
    have hβ : 0 ≤ β := by simp only [precisionPatchPrice] at hz; linarith
    intro X U
    change 2 * log (wilson (unit n) β U) - log (wilson (unit n) β (X*U)) -
      log (wilson (unit n) β (X⁻¹*U)) ≤ 2*(24*β)*_
    simp only [wilson,ContinuousMap.coe_mk,log_exp]
    linarith only [mul_le_mul_of_nonneg_left (opposite_action (unit n) X U) hβ]
  | cons s r =>
    have hs : 0 ≤ s := by simp only [precisionPatchPrice] at hz; linarith
    let W := evolve β n (schedule k (s :: r))
    have hh := tilted_pair (evolve_pos β n (schedule k (s :: r))) hs
      (output_variation k hs (evolve_pos β (dilate k n) (schedule k r))) (le_refl 0)
    have h0 : tilt W 0 = W := by ext V; simp [tilt_apply]
    change PairBound (tilt W 0) (4*s+24*0) at hh
    rwa [h0,mul_zero,add_zero] at hh

/-- All lattice sizes have the same penalty per forced unit of
curvature. The additive cost grows with the number of fine ancestors. -/
theorem generated_patch (H : Finset (Box n)) (r : List ℝ)
    (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β) (hs : ∀ s ∈ r, γ ≤ s)
    (he : ∀ i, Even (periods n (schedule k r) i))
    (hf : CanFix S) (hst : S ⊆ T) (hC : 0 ≤ C)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ C * faces V H 2)
    (U : Config n) {e : ℝ} (hu : ∀ X : Config n, (∀ l ∈ T, X l = U l) → e ≤ faces X H 2) :
    let W := evolve β n (schedule k r)
    let t := rate k * γ
    log (partialMass T W U) - log (partialMass T W 1) + t*e ≤
      (1+4*(precisionPatchPrice β r+96*t)*C/t)*(ancestry k r.length * H.card) := by
  let W := evolve β n (schedule k r)
  have hz : 0 ≤ precisionPatchPrice β r := by
    cases r with
    | nil => exact mul_nonneg (by norm_num) (hγ.le.trans hβ)
    | cons s r => exact mul_nonneg (by norm_num) (hγ.le.trans (hs s (by simp)))
  refine patch_comparison H hf (evolve_gauge β n (schedule k r)) (evolve_pos β n (schedule k r))
    (evolved_pair k r hz)
    hz hst (mul_pos (rate_pos k) hγ) hC hD ?_ U hu
  let F : C(Config n,ℝ) := ⟨fun V => Real.exp (rate k * γ * patch H V), by fun_prop⟩
  have hh := generated_moment H r hk hγ hβ hs he
  change (∫ V, F V ∂normalizedLaw volume W) ≤ _ at hh
  rw [integral_normalizedLaw _ _ (evolve_pos β n (schedule k r)) F,expectation,
    div_le_iff₀ (partition_pos volume W (evolve_pos β n (schedule k r)))] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
