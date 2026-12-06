/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi
import Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy
import Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum

/-!
# Regional Wilson energy with coherent boundary flux

An ordered rectangular boundary equal to a power of one group element
forces the sum of the interior chords. The Wilson energy controls deviations
of those chords from the elementary coherent chord up to a cubic error.
The Haar estimate converts a cost gap on the small values of a mark into a
lower bound using the full, same-variable regional partition.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalFlux

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open WilsonRegionalMinimum

private lemma pow_chord_lower (r : SU2) (k : ℕ) :
    (k : ℝ) * ‖quaternion r - 1‖ - ((k : ℝ) * ‖quaternion r - 1‖)^2 / 2 ≤
      ‖quaternion (r^k) - 1‖ := by
  have h := WilsonBianchi.norm_product_linear_error_le (List.replicate k r)
  simp only [List.map_replicate, List.prod_replicate, List.sum_replicate,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul] at h
  have ht := norm_add_le ((k : ℝ) • (quaternion r - 1) - (quaternion (r^k) - 1))
    (quaternion (r^k) - 1)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at ht
  linarith only [ht, h]

private lemma sum_square_deviation_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {a e : ℝ} (ha : 0 ≤ a) (h : (s.card : ℝ) * a - e ≤ ∑i ∈ s, c i) :
    (∑i ∈ s, (c i - a)^2) / 2 ≤
      (∑i ∈ s, (c i)^2) / 2 - (s.card : ℝ) * a^2 / 2 + a * e := by
  have he (i : ι) : (c i - a)^2 = (c i)^2 - (2 * a) * c i + a^2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul]
  have hb := mul_le_mul_of_nonneg_left h ha
  linarith only [hb]

/-- The literal ordered boundary controls the full interior Wilson energy.
The interior links range over all of SU(2), with no chart assumption. -/
theorem rectangle_action_gap_of_boundary_pow {n : ℕ}
    (u : ℕ → Fin n → SU2) (v : ℕ → ℕ → SU2) (m : ℕ) (r : SU2)
    (hr : (List.ofFn (u 0)).prod * (List.ofFn (fun t : Fin m => v t.val n)).prod *
      ((List.ofFn (u m)).prod)⁻¹ * ((List.ofFn (fun t : Fin m => v t.val 0)).prod)⁻¹ =
      r^(m*n)) :
    let face (t : ℕ) (i : Fin n) := u t i * v t (i.val + 1) * (u (t + 1) i)⁻¹ * (v t i.val)⁻¹
    let a := ‖quaternion r - 1‖
    (∑t ∈ range m, ∑i, (‖quaternion (face t i) - 1‖ - a)^2) / 2 ≤
      (∑t ∈ range m, ∑i, potential (face t i)) - (m*n : ℕ)*potential r +
        (m*n : ℕ)^2 * a^3 / 2 := by
  intro face a
  let s := (range m).product (univ : Finset (Fin n))
  let c (p : ℕ × Fin n) := ‖quaternion (face p.1 p.2) - 1‖
  have hsum (f : ℕ × Fin n → ℝ) :
      (∑i ∈ s, f i) = ∑t ∈ range m, ∑i, f (t,i) := sum_product (range m) univ f
  have hc : ((m*n : ℕ) : ℝ) * a - (((m*n : ℕ) : ℝ) * a)^2/2 ≤ ∑i ∈ s, c i := by
    have h := WilsonCutoffHolonomy.rectangle_chord_le_sum_faces u v m
    rw [hr] at h
    rw [hsum c]
    exact (pow_chord_lower r (m*n)).trans h
  have hs : s.card = m*n := by simp [s]
  have h := sum_square_deviation_le s c (show 0 ≤ a from norm_nonneg _)
    (by rw [hs]; exact hc)
  rw [hs, hsum (fun i => (c i - a)^2), hsum (fun i => (c i)^2)] at h
  simp only [c, norm_quaternion_sub_one_sq, ← mul_sum] at h
  have ha : a^2 = 2*potential r := norm_quaternion_sub_one_sq r
  rw [ha] at h
  linarith only [h, show a * ((((m*n : ℕ) : ℝ) * a)^2 / 2) =
    ((m*n : ℕ) : ℝ)^2 * a^3 / 2 by ring]

open StrongCouplingCrossing

/-- Put the axial profile on the physical direction-one links of the
four-dimensional torus. -/
def axialField {n : ℕ} (g : ZMod (n+3) → SU2) : SU2WilsonAveragedBlock.Field n :=
  fun (x, μ) => if μ = 1 then g (x 0) else 1

theorem axialField_holonomy {n : ℕ} (g : ZMod (n+3) → SU2) (p : Plaquette 4 n) :
    holonomy (fun i => axialField g (linkAt p i)) =
      if p.2.val = (0,1) then g (p.1 0 + 1) * (g (p.1 0))⁻¹ else 1 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, h⟩⟩
  change μ < ν at h
  fin_cases μ <;> fin_cases ν <;> simp [Fin.lt_def] at h <;>
    simp [holonomy, linkAt, axialField, step]

/-- An integer profile with unit steps in either direction gives regular
boundary data, including at the seam of the torus. -/
theorem axialField_power_regular {n : ℕ} (r : SU2) (h : ZMod (n+3) → ℤ)
    (hstep : ∀x, -1 ≤ h (x+1)-h x ∧ h (x+1)-h x ≤ 1) (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => axialField (fun x => r^(h x)) (linkAt p i))) - 1‖ ≤
      ‖quaternion r - 1‖ := by
  rw [axialField_holonomy]
  split_ifs with hp
  · rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
    have hb := hstep (p.1 0)
    let k := h (p.1 0 + 1) - h (p.1 0)
    have hk : k = -1 ∨ k = 0 ∨ k = 1 := by
      change -1 ≤ k ∧ k ≤ 1 at hb
      omega
    change ‖quaternion (r^k) - 1‖ ≤ ‖quaternion r - 1‖
    rcases hk with hk|hk|hk
    · rw [hk, zpow_neg_one]
      simpa only [inv_one, quaternion_one] using
        (SU2WilsonAveragedFiniteEnergy.norm_quaternion_inv_difference r 1).le
    · simp [hk, quaternion_one]
    · simp [hk]
  · simp [quaternion_one]

/-- A periodic integer tent has a unit increasing strip and a unit
decreasing strip, with a possible zero step at its peak. -/
def axialTent {n : ℕ} (x : ZMod (n+3)) : ℤ :=
  min (x.val : ℤ) ((n : ℤ) + 3 - (x.val : ℤ))

private lemma val_add_one {n : ℕ} (x : ZMod (n+3)) :
    (x+1).val = (x.val+1) % (n+3) := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]

theorem axialTent_step {n : ℕ} (x : ZMod (n+3)) :
    -1 ≤ axialTent (x+1) - axialTent x ∧ axialTent (x+1) - axialTent x ≤ 1 := by
  have hx := ZMod.val_lt x
  unfold axialTent
  rw [val_add_one]
  by_cases h : x.val+1 < n+3
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    omega
  · have he : x.val+1 = n+3 := by omega
    rw [he, Nat.mod_self]
    omega

theorem axialTent_step_eq_one {n : ℕ} (x : ZMod (n+3))
    (h : 2*(x.val+1) ≤ n+3) : axialTent (x+1) - axialTent x = 1 := by
  unfold axialTent
  rw [val_add_one, Nat.mod_eq_of_lt (by omega : x.val+1 < n+3)]
  push_cast
  omega

/-- A lower bound on a nonnegative mark in a finite Haar cavity. The
exceptional region pays the cost gap relative to the same trial weight as
the lower bound for the uncut regional partition. -/
theorem normalized_mark_lower_of_cost_gap {ι : Type*} [Fintype ι]
    (f mark : C(ι → SU2, ℝ)) (hf : ∀u, 0 < f u) (w : ι → SU2)
    {L b gap : ℝ} (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hmod : ∀x y, |Real.log (f x) - Real.log (f y)| ≤ L * (∑i, chordDistance (x i) (y i)))
    (hmark : ∀u, 0 ≤ mark u)
    (hgap : ∀u, mark u < b → f u ≤ f w * Real.exp (-gap)) :
    b * (1 - Real.exp ((Fintype.card ι : ℝ)*(5/2 + 16*Real.log L) - gap)) ≤
      (∫u, mark u * f u) / (∫u, f u) := by
  let Z := ∫u, f u
  let E := (Fintype.card ι : ℝ)*(5/2 + 16*Real.log L)
  have hZ : 0 < Z := WilsonBlockElimination.partition_pos volume f hf
  have hlog : Real.log (f w) - E ≤ Real.log Z := haar_log_partition_lower f hf hL hmod w
  have hratio : f w * Real.exp (-gap) ≤ Z * Real.exp (E-gap) := by
    have h := Real.exp_le_exp.mpr (show Real.log (f w) - gap ≤ Real.log Z + (E-gap) by
      linarith only [hlog])
    rwa [sub_eq_add_neg (Real.log (f w)), Real.exp_add, Real.exp_add,
      Real.exp_log (hf w), Real.exp_log hZ] at h
  have hp (u : ι → SU2) : b*f u - b*(f w * Real.exp (-gap)) ≤ mark u * f u := by
    by_cases h : mark u < b
    · have h₁ := mul_le_mul_of_nonneg_left (hgap u h) hb
      have h₂ := mul_nonneg (hmark u) (hf u).le
      linarith only [h₁, h₂]
    · have h₁ := mul_le_mul_of_nonneg_right (le_of_not_gt h) (hf u).le
      have h₂ := mul_nonneg hb (mul_nonneg (hf w).le (Real.exp_pos (-gap)).le)
      linarith only [h₁, h₂]
  have hi {g : (ι → SU2) → ℝ} (hg : Continuous g) : Integrable g volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi (by fun_prop : Continuous (fun u => b*f u - b*(f w * Real.exp (-gap)))))
    (hi (mark.continuous.mul f.continuous)) hp
  rw [integral_sub ((hi f.continuous).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  apply (le_div_iff₀ hZ).2
  have hb' := mul_le_mul_of_nonneg_left hratio hb
  change b*Z - b*(f w * Real.exp (-gap)) ≤ ∫u, mark u * f u at h
  change b * (1 - Real.exp (E-gap))*Z ≤ _
  linarith only [h, hb', show b * (1 - Real.exp (E-gap))*Z = b*Z - b*(Z*Real.exp (E-gap)) by ring]

section WilsonCavity

open SU2WilsonAveragedBlock (Field)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open SU2WilsonAveragedFiniteEnergy (norm_holonomy_difference_le potential_difference_le)
open WilsonFieldPartition (sector sector_bounds sector_energy_lower continuous_sector)

variable {n : ℕ}

/-- Wilson interactions kept in a cavity, with the complementary exterior
action factored out. `P` can be the plaquettes incident to the free links. -/
def cavityAction (P : Finset (Plaquette 4 n)) : C(Field n, ℝ) :=
  ∑ p ∈ P, plaquetteAction p

lemma cavityAction_apply (P : Finset (Plaquette 4 n)) (U : Field n) :
    cavityAction P U = ∑p ∈ P, potential (holonomy (fun i => U (linkAt p i))) := by
  simp only [cavityAction, ContinuousMap.sum_apply, plaquetteAction_apply]

def cavityWeight (D : Finset (Link 4 n)) (P : Finset (Plaquette 4 n)) (β : ℝ)
    (b : Field n) : C(D → SU2, ℝ) :=
  ⟨fun u => Real.exp (-β*cavityAction P (Function.updateFinset b D u)),
    Real.continuous_exp.comp (continuous_const.mul ((cavityAction P).continuous.comp
      (WilsonPinnedIntegral.continuous_updateFinset b D)))⟩

lemma cavityWeight_pos (D : Finset (Link 4 n)) (P : Finset (Plaquette 4 n)) (β : ℝ)
    (b : Field n) (u : D → SU2) : 0 < cavityWeight D P β b u := Real.exp_pos _

def cavityPartition (D : Finset (Link 4 n)) (P : Finset (Plaquette 4 n)) (β : ℝ)
    (b : Field n) : ℝ := ∫u, cavityWeight D P β b u

lemma cavityPartition_pos (D : Finset (Link 4 n)) (P : Finset (Plaquette 4 n)) (β : ℝ)
    (b : Field n) : 0 < cavityPartition D P β b :=
  WilsonBlockElimination.partition_pos volume _ (cavityWeight_pos D P β b)

lemma cavityWeight_log_modulus (D : Finset (Link 4 n)) (P : Finset (Plaquette 4 n))
    {β : ℝ} (hβ : 0 ≤ β) (b : Field n) (u v : D → SU2) :
    |Real.log (cavityWeight D P β b u) - Real.log (cavityWeight D P β b v)| ≤
      (6*β) * ∑i, chordDistance (u i) (v i) := by
  let U := Function.updateFinset b D u
  let V := Function.updateFinset b D v
  let c (l : Link 4 n) := chordDistance (U l) (V l)
  have hs : (∑l, c l) = ∑i : D, chordDistance (u i) (v i) := by
    rw [← sum_subset (subset_univ D) (fun l _ hl => by
      simp [c, U, V, Function.updateFinset, hl, chordDistance]), ← sum_coe_sort D c]
    apply sum_congr rfl
    intro i _
    simp only [c, U, V, Function.updateFinset, dite_eq_left i.property]
  have ha : |cavityAction P U - cavityAction P V| ≤ 6 * ∑l, c l := by
    rw [cavityAction_apply, cavityAction_apply, ← sum_sub_distrib]
    calc
      _ ≤ ∑p ∈ P, |potential (holonomy (fun i => U (linkAt p i))) -
        potential (holonomy (fun i => V (linkAt p i)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑p ∈ P, ∑i, c (linkAt p i) :=
        sum_le_sum (fun p _ => (potential_difference_le _ _).trans
          (norm_holonomy_difference_le _ _))
      _ ≤ ∑p : Plaquette 4 n, ∑i, c (linkAt p i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
          exact sum_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := SU2WilsonAveragedCurvature.sum_linkAt_total c
  change |Real.log (Real.exp (-β*cavityAction P U)) -
    Real.log (Real.exp (-β*cavityAction P V))| ≤ _
  rw [Real.log_exp, Real.log_exp, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg hβ, ← hs]
  exact (mul_le_mul_of_nonneg_left ha hβ).trans_eq (by ring)

/-- The literal sector mass keeps its same-variable conditional divisor.
Multiplying by the explicit boundary partition ratio gives a uniform
zeroth-order price. The entropy counts free links, even on a large torus. -/
theorem sector_mass_mul_boundary_ratio_le (D : Finset (Link 4 n))
    (P : Finset (Plaquette 4 n)) (B : Finset (Site 4 n))
    (hP : B ×ˢ (univ : Finset (Plane 4)) ⊆ P) {β θ : ℝ}
    (hβ : 1 ≤ 6*β) (hθ : 0 < θ) (b : Field n) :
    let M := ∫u : D → SU2, sector θ B (Function.updateFinset b D u) * cavityWeight D P β b u
    (cavityPartition D P β b / cavityPartition D P β 1) * (M / cavityPartition D P β b) ≤
      Real.exp ((D.card : ℝ)*(5/2+16*Real.log (6*β)) - β*(θ^2/8)*B.card) := by
  intro M
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  let g := cavityWeight D P β (1 : Field n)
  let A := (D.card : ℝ)*(5/2+16*Real.log (6*β))
  let price := β*(θ^2/8)*B.card
  let Z := cavityPartition D P β (1 : Field n)
  have hZ : 0 < Z := cavityPartition_pos D P β 1
  have hgb : g (1 : D → SU2) = 1 := by
    have he : Function.updateFinset (1 : Field n) D (1 : D → SU2) = 1 := by
      funext i
      by_cases hi : i ∈ D <;> simp [Function.updateFinset, hi]
    change Real.exp (-β*cavityAction P (Function.updateFinset (1 : Field n) D 1)) = 1
    rw [he, cavityAction_apply]
    simp [holonomy, Thermal.potential_eq, Thermal.scalar]
  have hlog := haar_log_partition_lower g (cavityWeight_pos D P β 1) hβ
    (cavityWeight_log_modulus D P hβ₀ 1) 1
  rw [hgb, Real.log_one, zero_sub, Fintype.card_coe] at hlog
  have hZlower : Real.exp (-A) ≤ Z := by
    rw [← Real.exp_log hZ]
    exact Real.exp_le_exp.mpr hlog
  have hm : M ≤ Real.exp (-price) := by
    have hp (u : D → SU2) :
        sector θ B (Function.updateFinset b D u) * cavityWeight D P β b u ≤ Real.exp (-price) := by
      let U := Function.updateFinset b D u
      by_cases h : 0 < sector θ B U
      · have hb := (sector_energy_lower hθ B U h).trans
          (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => (potential_bounds _).1))
        rw [← cavityAction_apply] at hb
        have hf : cavityWeight D P β b u ≤ Real.exp (-price) :=
          Real.exp_le_exp.mpr (by dsimp only [price]; nlinarith only [mul_le_mul_of_nonneg_left hb hβ₀])
        exact (mul_le_of_le_one_left (cavityWeight_pos D P β b u).le (sector_bounds θ B U).2).trans hf
      · have hz : sector θ B U = 0 := le_antisymm (le_of_not_gt h) (sector_bounds θ B U).1
        change sector θ B U * _ ≤ _
        rw [hz, zero_mul]
        exact Real.exp_nonneg _
    have hi := ((continuous_sector θ B).comp
      (WilsonPinnedIntegral.continuous_updateFinset b D)).mul (cavityWeight D P β b).continuous
    have hI : Integrable (fun u : D → SU2 => sector θ B (Function.updateFinset b D u) *
        cavityWeight D P β b u) volume :=
      hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hI (integrable_const _) hp
  have hb₀ := (cavityPartition_pos D P β b).ne'
  have he : cavityPartition D P β b / Z * (M / cavityPartition D P β b) = M / Z := by
    field_simp [hb₀, hZ.ne']
  change cavityPartition D P β b / Z * (M / cavityPartition D P β b) ≤ Real.exp (A-price)
  rw [he]
  apply (div_le_iff₀ hZ).mpr
  calc
    M ≤ Real.exp (-price) := hm
    _ = Real.exp (A-price)*Real.exp (-A) := by
      rw [← Real.exp_add, show A-price + -A = -price by ring]
    _ ≤ Real.exp (A-price)*Z := mul_le_mul_of_nonneg_left hZlower (Real.exp_pos _).le

end WilsonCavity

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalFlux
