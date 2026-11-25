/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWordTaylor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Holonomy along a strip of good plaquettes

Each side plaquette bounds the change of one ordered edge after transport
to its upper copy. Along a closed rim the endpoint connectors coincide.
The resulting bound on the rim chord accumulates linearly with the number
of layers of good side plaquettes.
When distinct plaquettes each have a private pivot link, their
holonomies are also exact product-Haar coordinates on that fiber.
A rectangular filling bounds the rim chord by its interior faces.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy

open Finset SU2WilsonBlockPilot SU2WilsonCoordinates

section PivotCoordinates

variable {G : Type*} [Group G]

private def oriented (reverse : Bool) (u : G) : G :=
  if reverse then u⁻¹ else u

/-- Solve the ordered holonomy `a * u^±1 * b` for the pivot `u`. -/
def solvePivot (a b : G) (reverse : Bool) (h : G) : G :=
  oriented reverse (a⁻¹ * h * b⁻¹)

theorem holonomy_solvePivot (a b : G) (reverse : Bool) (h : G) :
    a * (if reverse then (solvePivot a b reverse h)⁻¹ else solvePivot a b reverse h) * b = h := by
  cases reverse <;> simp [solvePivot, oriented] <;> group

open MeasureTheory MeasureTheory.Measure

variable [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ] [IsInvInvariant μ]

/-- With the other links fixed, solve all private pivots using their
ordered holonomies. Both orientations preserve the Haar coordinate. -/
theorem measurePreserving_solvePivots {ι : Type*} [Fintype ι] [SigmaFinite μ]
    (a b : ι → G) (reverse : ι → Bool) :
    MeasurePreserving (fun h i => solvePivot (a i) (b i) (reverse i) (h i))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  apply measurePreserving_pi
  intro i
  have hm : MeasurePreserving (fun h => (a i)⁻¹ * h * (b i)⁻¹) μ μ :=
    (measurePreserving_mul_right μ (b i)⁻¹).comp
      (measurePreserving_mul_left μ (a i)⁻¹)
  cases hr : reverse i
  · exact hm
  · exact (measurePreserving_inv μ).comp hm

/-- In the private-pivot chart the entire weight is pulled back with
the same product measure, including cutoff factors and normalizers. -/
theorem integral_solvePivots {ι : Type*} [Fintype ι] [SigmaFinite μ]
    (a b : ι → G) (reverse : ι → Bool) (F : (ι → G) → ℝ)
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : ι => μ)) :
    (∫ h, F (fun i => solvePivot (a i) (b i) (reverse i) (h i)) ∂(Measure.pi fun _ : ι => μ)) =
      ∫ u, F u ∂(Measure.pi fun _ : ι => μ) := by
  have hm := measurePreserving_solvePivots μ a b reverse
  have hmap := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable F _ from hm.map_eq.symm ▸ hF)
  rw [hm.map_eq] at hmap
  exact hmap.symm

/-- Two successive pivot layers preserve product Haar when the prefixes
and suffixes in the second layer read only the solved first layer. -/
theorem measurePreserving_solvePivotLayers {ι κ : Type*} [Fintype ι] [Fintype κ]
    [SigmaFinite μ] [MeasurableMul₂ G] (a b : ι → G) (reverse : ι → Bool)
    (c d : (ι → G) → κ → G) (reverse₂ : κ → Bool)
    (hc : ∀ j, Measurable (fun u => c u j)) (hd : ∀ j, Measurable (fun u => d u j)) :
    MeasurePreserving (fun h : (ι → G) × (κ → G) =>
      let u := fun i => solvePivot (a i) (b i) (reverse i) (h.1 i)
      (u, fun j => solvePivot (c u j) (d u j) (reverse₂ j) (h.2 j)))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)) := by
  let first (h : ι → G) (i : ι) := solvePivot (a i) (b i) (reverse i) (h i)
  let second (h : ι → G) (v : κ → G) (j : κ) :=
    solvePivot (c (first h) j) (d (first h) j) (reverse₂ j) (v j)
  have hfirst : MeasurePreserving first (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_solvePivots μ a b reverse
  refine hfirst.skew_product (g := second) ?_ ?_
  · apply measurable_pi_lambda
    intro j
    have hbase : Measurable (fun h : (ι → G) × (κ → G) => first h.1) :=
      hfirst.measurable.comp measurable_fst
    have hv : Measurable (fun h : (ι → G) × (κ → G) => h.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have hm : Measurable (fun h : (ι → G) × (κ → G) =>
        (c (first h.1) j)⁻¹ * h.2 j * (d (first h.1) j)⁻¹) :=
      (((hc j).comp hbase).inv.mul hv).mul ((hd j).comp hbase).inv
    cases hx : reverse₂ j <;> simp only [Function.uncurry, second, solvePivot, oriented, hx,
      Bool.false_eq_true, ite_false, ite_true]
    · exact hm
    · exact hm.inv
  · exact ae_of_all _ fun h =>
      (measurePreserving_solvePivots μ (c (first h)) (d (first h)) reverse₂).map_eq

end PivotCoordinates

private theorem prod_transport {G : Type*} [Group G] {n : ℕ} (w : Fin n → G)
    (c : ℕ → G) :
    (List.ofFn (fun i : Fin n => c i.val * w i * (c (i.val + 1))⁻¹)).prod =
      c 0 * (List.ofFn w).prod * (c n)⁻¹ := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, zero_add]
    have htail := ih (fun i => w i.succ) (fun i => c (i + 1))
    rw [htail]
    group

private theorem norm_relative_chord (a b : SU2) :
    ‖quaternion a - quaternion b‖ = ‖quaternion (a * b⁻¹) - 1‖ := by
  calc
    _ = ‖(quaternion a - quaternion b) * quaternion b⁻¹‖ := by
      rw [norm_mul, norm_quaternion, mul_one]
    _ = _ := by rw [sub_mul, ← quaternion_mul, ← quaternion_mul, mul_inv_cancel, quaternion_one]

private theorem norm_row_transport_le {n : ℕ} (a b : Fin n → SU2) (c : ℕ → SU2) :
    ‖quaternion (List.ofFn a).prod - quaternion (c 0 * (List.ofFn b).prod * (c n)⁻¹)‖ ≤
      ∑ i, ‖quaternion (a i * c (i.val + 1) * (b i)⁻¹ * (c i.val)⁻¹) - 1‖ := by
  let b' (i : Fin n) := c i.val * b i * (c (i.val + 1))⁻¹
  have hword := WilsonActionTaylor.norm_word_difference (List.ofFn (fun i => (a i, b' i)))
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at hword
  have hside (i : Fin n) : ‖quaternion (a i) - quaternion (b' i)‖ =
      ‖quaternion (a i * c (i.val + 1) * (b i)⁻¹ * (c i.val)⁻¹) - 1‖ := by
    rw [norm_relative_chord]
    congr 2
    dsimp only [b']
    group
  simp_rw [hside] at hword
  simpa only [show (List.ofFn b').prod = _ from prod_transport b c] using hword

/-- The chord of a closed ordered word changes by at most the sum of
the chord lengths of the side plaquettes. The endpoints of the connector
word are identified so that its transport acts by conjugation. -/
theorem abs_loop_chord_sub_le {n : ℕ} (a b : Fin n → SU2) (c : ℕ → SU2)
    (hclosed : c n = c 0) :
    |‖quaternion (List.ofFn a).prod - 1‖ - ‖quaternion (List.ofFn b).prod - 1‖| ≤
      ∑ i, ‖quaternion (a i * c (i.val + 1) * (b i)⁻¹ * (c i.val)⁻¹) - 1‖ := by
  have hword := norm_row_transport_le a b c
  rw [hclosed] at hword
  have hconj : ‖quaternion (c 0 * (List.ofFn b).prod * (c 0)⁻¹) - 1‖ =
      ‖quaternion (List.ofFn b).prod - 1‖ := by
    have hunit : quaternion (c 0) * quaternion (c 0)⁻¹ = 1 := by
      rw [← quaternion_mul, mul_inv_cancel, quaternion_one]
    have hsub : quaternion (c 0 * (List.ofFn b).prod * (c 0)⁻¹) - 1 =
        quaternion (c 0) * (quaternion (List.ofFn b).prod - 1) * quaternion (c 0)⁻¹ := by
      rw [quaternion_mul, quaternion_mul, mul_sub, sub_mul, mul_one, hunit]
    rw [hsub, norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]
  rw [← hconj]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa only [sub_sub_sub_cancel_right] using hword

private theorem norm_quaternion_mul_sub_mul (c a b d : SU2) :
    ‖quaternion (c * a * d) - quaternion (c * b * d)‖ = ‖quaternion a - quaternion b‖ := by
  simp only [quaternion_mul, ← sub_mul, ← mul_sub, norm_mul, norm_quaternion, one_mul, mul_one]

private def verticalProduct (v : ℕ → ℕ → SU2) (m i : ℕ) : SU2 :=
  (List.ofFn (fun t : Fin m => v t.val i)).prod

private theorem verticalProduct_succ (v : ℕ → ℕ → SU2) (m i : ℕ) :
    verticalProduct v (m + 1) i = verticalProduct v m i * v m i := by
  unfold verticalProduct
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp

/-- For a width-`n`, height-`m` rectangle, the ordered boundary chord
is bounded by the sum of the chords of the `m*n` filling plaquettes. -/
theorem rectangle_chord_le_sum_faces {n : ℕ} (u : ℕ → Fin n → SU2) (v : ℕ → ℕ → SU2)
    (m : ℕ) :
    ‖quaternion ((List.ofFn (u 0)).prod * (List.ofFn (fun t : Fin m => v t.val n)).prod *
      ((List.ofFn (u m)).prod)⁻¹ * ((List.ofFn (fun t : Fin m => v t.val 0)).prod)⁻¹) - 1‖ ≤
      ∑ t ∈ range m, ∑ i, ‖quaternion (u t i * v t (i.val + 1) * (u (t + 1) i)⁻¹ * (v t i.val)⁻¹) - 1‖ := by
  let p (t : ℕ) := (List.ofFn (u t)).prod
  have bound (height : ℕ) :
      ‖quaternion (p 0 * verticalProduct v height n) -
        quaternion (verticalProduct v height 0 * p height)‖ ≤
        ∑ t ∈ range height, ∑ i,
          ‖quaternion (u t i * v t (i.val + 1) * (u (t + 1) i)⁻¹ * (v t i.val)⁻¹) - 1‖ := by
    induction height with
    | zero => simp [verticalProduct]
    | succ h ih =>
      let left := verticalProduct v h 0
      let right := p 0 * verticalProduct v h n
      let row := v h 0 * p (h + 1) * (v h n)⁻¹
      rw [Finset.sum_range_succ, verticalProduct_succ, verticalProduct_succ, ← mul_assoc]
      change ‖quaternion (right * v h n) - quaternion (left * v h 0 * p (h + 1))‖ ≤ _
      have last_eq : left * v h 0 * p (h + 1) = (left * row) * v h n := by
        dsimp only [row]
        group
      rw [last_eq]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (quaternion ((left * p h) * v h n)) _).trans ?_
      apply add_le_add
      · simpa only [one_mul] using
          ((norm_quaternion_mul_sub_mul 1 right (left * p h) (v h n)).le.trans ih)
      · exact (norm_quaternion_mul_sub_mul left (p h) row (v h n)).le.trans
          (norm_row_transport_le (u h) (u (h + 1)) (v h))
  simpa only [norm_relative_chord, mul_inv_rev, mul_assoc, verticalProduct, p] using bound m

/-- On `m` layers whose side chords are at most `θ`, a rim of length `n`
loses at most `m*n*θ` of its chord. -/
theorem loop_chord_ge_of_strip {n : ℕ} (w : ℕ → Fin n → SU2) (c : ℕ → ℕ → SU2)
    {θ : ℝ} {m : ℕ} (hclosed : ∀ t < m, c t n = c t 0)
    (hside : ∀ t < m, ∀ i : Fin n,
      ‖quaternion (w t i * c t (i.val + 1) * (w (t + 1) i)⁻¹ * (c t i.val)⁻¹) - 1‖ ≤ θ) :
    ‖quaternion (List.ofFn (w 0)).prod - 1‖ - (m : ℝ) * n * θ ≤
      ‖quaternion (List.ofFn (w m)).prod - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun t ht => hclosed t (ht.trans (Nat.lt_succ_self m)))
      (fun t ht => hside t (ht.trans (Nat.lt_succ_self m)))
    have hstep := (abs_loop_chord_sub_le (w m) (w (m + 1)) (c m)
      (hclosed m (Nat.lt_succ_self m))).trans
        (Finset.sum_le_sum (fun i _ => hside m (Nat.lt_succ_self m) i))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hstep
    rw [Nat.cast_succ]
    nlinarith only [hprev, (abs_le.mp hstep).2]

/-- If only the layers in `bad` can have a rim chord above `A`, then the
first good filling is reached within `bad.card` steps. -/
theorem loop_chord_le_of_filled_layer {n m : ℕ} (w : ℕ → Fin n → SU2) (c : ℕ → ℕ → SU2)
    (bad : Finset ℕ) {A θ : ℝ} (hθ : 0 ≤ θ) (hcard : bad.card ≤ m)
    (hclosed : ∀ t < m, c t n = c t 0)
    (hside : ∀ t < m, ∀ i : Fin n,
      ‖quaternion (w t i * c t (i.val + 1) * (w (t + 1) i)⁻¹ * (c t i.val)⁻¹) - 1‖ ≤ θ)
    (hfill : ∀ t ≤ m, t ∉ bad → ‖quaternion (List.ofFn (w t)).prod - 1‖ ≤ A) :
    ‖quaternion (List.ofFn (w 0)).prod - 1‖ ≤ A + (bad.card : ℝ) * n * θ := by
  have exists_filled : ∃ t ∈ range (bad.card + 1), t ∉ bad := by
    by_contra! hall
    have hsubset : range (bad.card + 1) ⊆ bad := fun t ht => hall t ht
    have h := card_le_card hsubset
    rw [card_range] at h
    omega
  obtain ⟨t, ht, hnot⟩ := exists_filled
  have htbad : t ≤ bad.card := Nat.le_of_lt_succ (mem_range.mp ht)
  have htm := htbad.trans hcard
  have hbound := loop_chord_ge_of_strip w c (m := t)
    (fun k hk => hclosed k (hk.trans_le htm)) (fun k hk => hside k (hk.trans_le htm))
  have hbudget : (t : ℝ) * n * θ ≤ (bad.card : ℝ) * n * θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast htbad)
      (Nat.cast_nonneg n)) hθ
  linarith only [hbound, hfill t htm hnot, hbudget]

/-- A rim with trivial reference holonomy pays its squared chord using the
sum of the squared relative chords of its ordered edges. -/
theorem sq_loop_chord_le_sum_sq {n : ℕ} (w b : Fin n → SU2)
    (hb : (List.ofFn b).prod = 1) :
    ‖quaternion (List.ofFn w).prod - 1‖ ^ 2 ≤
      (n : ℝ) * ∑ i, ‖quaternion (w i) - quaternion (b i)‖ ^ 2 := by
  have h := WilsonActionTaylor.norm_word_difference (List.ofFn (fun i => (w i, b i)))
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at h
  rw [hb, quaternion_one] at h
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
    (f := fun i => ‖quaternion (w i) - quaternion (b i)‖)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [card_univ, Fintype.card_fin] using hcs

/-- Every layer contributes the square of the chord still required by the
side faces. The estimate uses all edges of each rim. -/
theorem sum_sq_strip_loss_le {n m : ℕ}
    (w b : ℕ → Fin n → SU2) (c : ℕ → ℕ → SU2) {a θ : ℝ}
    (ha : a ≤ ‖quaternion (List.ofFn (w 0)).prod - 1‖)
    (hb : ∀ t ≤ m, (List.ofFn (b t)).prod = 1)
    (hclosed : ∀ t < m, c t n = c t 0)
    (hside : ∀ t < m, ∀ i : Fin n,
      ‖quaternion (w t i * c t (i.val + 1) * (w (t + 1) i)⁻¹ * (c t i.val)⁻¹) - 1‖ ≤ θ) :
    ∑ t ∈ range (m + 1), (max 0 (a - (t : ℝ) * n * θ)) ^ 2 ≤
      (n : ℝ) * ∑ t ∈ range (m + 1), ∑ i, ‖quaternion (w t i) - quaternion (b t i)‖ ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have htm : t ≤ m := Nat.le_of_lt_succ (mem_range.mp ht)
  have hstep := loop_chord_ge_of_strip w c
    (fun s hs => hclosed s (hs.trans_le htm)) (fun s hs => hside s (hs.trans_le htm))
  have hremaining : max 0 (a - (t : ℝ) * n * θ) ≤ ‖quaternion (List.ofFn (w t)).prod - 1‖ :=
    max_le (norm_nonneg _) ((sub_le_sub_right ha _).trans hstep)
  exact (pow_le_pow_left₀ (le_max_left _ _) hremaining 2).trans
    (sq_loop_chord_le_sum_sq (w t) (b t) (hb t htm))

end Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy
