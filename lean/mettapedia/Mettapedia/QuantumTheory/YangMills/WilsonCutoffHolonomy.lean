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
Scaling the logarithms in an ordered word has a quadratic error
relative to affine interpolation of its two endpoints.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff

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

section RadialWords

private def radialFactor (a : Vector × SU2) : ℝ → ℍ :=
  fun t => quaternion (expChart (t • a.1)) * quaternion a.2

/-- Scale the logarithms in an ordered word with fixed unitary factors. -/
def radialWord (xs : List (Vector × SU2)) : ℝ → ℍ :=
  fun t => (xs.map (fun a => radialFactor a t)).prod

/-- The total angular speed of the moving factors, counted in word order. -/
def radialLength (xs : List (Vector × SU2)) : ℝ :=
  (xs.map (fun a => ‖a.1‖)).sum

private lemma radialLength_nonneg (xs : List (Vector × SU2)) : 0 ≤ radialLength xs := by
  apply List.sum_nonneg
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  exact norm_nonneg a.1

private lemma contDiff_radialFactor (a : Vector × SU2) : ContDiff ℝ ω (radialFactor a) := by
  have hline : ContDiff ℝ ω (fun t : ℝ => t • imaginary a.1) :=
    contDiff_id.smul contDiff_const
  change ContDiff ℝ ω (fun t : ℝ => quaternion (expChart (t • a.1)) * quaternion a.2)
  simpa only [quaternion_expChart, map_smul, Function.comp_apply] using
    (contDiff_quaternion_exp.comp hline).mul
      (contDiff_const (c := quaternion a.2))

private lemma hasDerivAt_radialFactor (a : Vector × SU2) (t : ℝ) :
    HasDerivAt (radialFactor a) (imaginary a.1 * radialFactor a t) t := by
  change HasDerivAt (fun t : ℝ => quaternion (expChart (t • a.1)) * quaternion a.2) _ t
  simpa only [radialFactor, quaternion_expChart, map_smul, mul_assoc] using
    (hasDerivAt_exp_smul_const' (imaginary a.1) t).mul_const (quaternion a.2)

private lemma iteratedDeriv_radialFactor (a : Vector × SU2) (k : ℕ) :
    iteratedDeriv k (radialFactor a) = fun t => (imaginary a.1)^k * radialFactor a t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [pow_succ, mul_assoc] using
      ((hasDerivAt_radialFactor a t).const_mul ((imaginary a.1)^k)).deriv

private lemma contDiff_radialWord (xs : List (Vector × SU2)) :
    ContDiff ℝ ω (radialWord xs) := by
  induction xs with
  | nil => exact contDiff_const
  | cons a xs ih => exact (contDiff_radialFactor a).mul ih

private lemma norm_iteratedFDeriv_radialWord_le (xs : List (Vector × SU2))
    (t : ℝ) (k : ℕ) : ‖iteratedFDeriv ℝ k (radialWord xs) t‖ ≤ (radialLength xs)^k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => simp [radialWord]
    | succ k =>
      rw [show radialWord [] = (fun _ : ℝ => (1 : ℍ)) from rfl]
      simp [radialLength, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | cons a xs ih =>
    have ha (j : ℕ) : ‖iteratedFDeriv ℝ j (radialFactor a) t‖ ≤ ‖a.1‖^j * 1 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_radialFactor]
      simp [radialFactor, norm_mul, norm_pow, norm_imaginary, norm_quaternion]
    change ‖iteratedFDeriv ℝ k (fun t => radialFactor a t * radialWord xs t) t‖ ≤
      (‖a.1‖ + radialLength xs)^k
    simpa only [mul_one] using norm_iteratedFDeriv_mul_envelope
      (contDiff_radialFactor a) (contDiff_radialWord xs) (norm_nonneg a.1)
      (radialLength_nonneg xs) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      t ha (fun j => by simpa only [mul_one] using ih j) k

/-- Every derivative along simultaneous radial motion is bounded by the
total angular speed raised to its order. Inverse links use negative
logarithms in the same ordered word. -/
theorem norm_iteratedDeriv_radialWord_le (xs : List (Vector × SU2))
    (t : ℝ) (k : ℕ) : ‖iteratedDeriv k (radialWord xs) t‖ ≤ (radialLength xs)^k := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedFDeriv_radialWord_le xs t k

/-- Along an ordered radial word, the error relative to its endpoints
is quadratic in total angular speed and vanishes at the upper endpoint. -/
theorem norm_radialWord_interpolation_error (xs : List (Vector × SU2))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖radialWord xs r - ((1-r) • radialWord xs 0 + r • radialWord xs 1)‖ ≤
      (1-r) * (radialLength xs)^2 := by
  let f := radialWord xs
  let B := (radialLength xs)^2
  have hf (u : ℝ) : HasDerivAt f (deriv f u) u :=
    ((contDiff_radialWord xs).differentiable (by simp) u).hasDerivAt
  have hf' : Differentiable ℝ (deriv f) :=
    (((contDiff_radialWord xs).of_le (by norm_num : (1 + 1 : ℕ∞ω) ≤ ω)).deriv')
      |>.differentiable (by norm_num)
  have heq : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd2 (u : ℝ) : ‖deriv (deriv f) u‖ ≤ B := by
    have h := norm_iteratedDeriv_radialWord_le xs u 2
    change ‖iteratedDeriv 2 f u‖ ≤ B at h
    rwa [heq] at h
  have hosc (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      ‖deriv f v - deriv f u‖ ≤ B := by
    refine (Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf' x)
      (fun x _ => hd2 x) (convex_Icc 0 1) hu hv).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr ⟨by linarith [hu.2,hv.1],
      by linarith [hv.2,hu.1]⟩)
  have hsub (q : ℍ) (t : ℝ) :
      HasDerivWithinAt (fun y => f y - y • q) (deriv f t - q) (Set.Icc (0 : ℝ) 1) t := by
    have hscale : HasDerivAt (fun y : ℝ => y • q) q t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const q
    exact ((hf t).fun_sub hscale).hasDerivWithinAt
  have hsecant (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖f 1 - f 0 - deriv f u‖ ≤ B := by
    simpa only [one_smul, zero_smul, sub_zero, sub_right_comm] using
      norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => hsub (deriv f u) t)
        (fun t ht => hosc u t hu ⟨ht.1,ht.2.le⟩)
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖deriv f t - (f 1 - f 0)‖ ≤ B := by
    rw [norm_sub_rev]
    exact hsecant t ht
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => hsub (f 1 - f 0) t) hbound
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hr
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2)] at h
  have he : (f r - r • (f 1 - f 0)) - (f 1 - (1 : ℝ) • (f 1 - f 0)) =
      f r - ((1-r) • f 0 + r • f 1) := by
    simp only [one_smul, smul_sub, sub_smul]
    abel
  change ‖f r - ((1-r) • f 0 + r • f 1)‖ ≤ (1-r) * B
  calc
    _ = ‖(f r - r • (f 1 - f 0)) - (f 1 - (1 : ℝ) • (f 1 - f 0))‖ := congrArg norm he.symm
    _ ≤ B * -(r - 1) := h
    _ = (1-r) * B := by ring

/-- Simultaneous radial motion bounds the physical chord by its endpoint
chords and the same quadratic error. -/
theorem norm_radialWord_sub_one_le (xs : List (Vector × SU2))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖radialWord xs r - 1‖ ≤
      r * ‖radialWord xs 1 - 1‖ +
        (1-r) * (‖radialWord xs 0 - 1‖ + (radialLength xs)^2) := by
  let f := radialWord xs
  have he : f r - 1 =
      (f r - ((1-r) • f 0 + r • f 1)) + ((1-r) • (f 0 - 1) + r • (f 1 - 1)) := by
    simp only [sub_smul, smul_sub, one_smul]
    abel
  change ‖f r - 1‖ ≤ _
  rw [he]
  have hI := norm_radialWord_interpolation_error xs hr
  have hT := norm_add_le ((1-r) • (f 0 - 1)) (r • (f 1 - 1))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.mpr hr.2)] at hT
  have h := norm_add_le (f r - ((1-r) • f 0 + r • f 1)) ((1-r) • (f 0 - 1) + r • (f 1 - 1))
  dsimp only [f] at h hT
  linarith only [h, hT, hI, mul_add (1-r) ‖radialWord xs 0 - 1‖ ((radialLength xs)^2)]

end RadialWords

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

/-- Common prefixes and suffixes preserve the chord difference of two
ordered path products. -/
theorem norm_quaternion_mul_sub_mul (c a b d : SU2) :
    ‖quaternion (c * a * d) - quaternion (c * b * d)‖ = ‖quaternion a - quaternion b‖ := by
  simp only [quaternion_mul, ← sub_mul, ← mul_sub, norm_mul, norm_quaternion, one_mul, mul_one]

/-- Swapping two distinct axis steps has exactly the plaquette chord as
its cost, including when either or both axes are followed backwards.
The positive sides are a then b and c then d. -/
theorem norm_square_paths_corner_eq (a b c d : SU2) :
    let h := ‖quaternion (a * b * d⁻¹ * c⁻¹) - 1‖
    ‖quaternion (a * b) - quaternion (c * d)‖ = h ∧
    ‖quaternion (a⁻¹ * c) - quaternion (b * d⁻¹)‖ = h ∧
    ‖quaternion (c⁻¹ * a) - quaternion (d * b⁻¹)‖ = h ∧
    ‖quaternion (b⁻¹ * a⁻¹) - quaternion (d⁻¹ * c⁻¹)‖ = h := by
  dsimp only
  have hbase : ‖quaternion (a * b) - quaternion (c * d)‖ =
      ‖quaternion (a * b * d⁻¹ * c⁻¹) - 1‖ := by
    rw [norm_relative_chord]
    congr 2
    group
  have hright := norm_quaternion_mul_sub_mul a (a⁻¹ * c) (b * d⁻¹) d
  rw [show a * (a⁻¹ * c) * d = c * d by group,
    show a * (b * d⁻¹) * d = a * b by group, norm_sub_rev] at hright
  have hleft := norm_quaternion_mul_sub_mul c (c⁻¹ * a) (d * b⁻¹) b
  rw [show c * (c⁻¹ * a) * b = a * b by group,
    show c * (d * b⁻¹) * b = c * d by group] at hleft
  have htop := norm_quaternion_mul_sub_mul (a * b) (b⁻¹ * a⁻¹) (d⁻¹ * c⁻¹) (c * d)
  rw [show (a * b) * (b⁻¹ * a⁻¹) * (c * d) = c * d by group,
    show (a * b) * (d⁻¹ * c⁻¹) * (c * d) = a * b by group, norm_sub_rev] at htop
  exact ⟨hbase, hright.symm.trans hbase, hleft.symm.trans hbase, htop.symm.trans hbase⟩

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
