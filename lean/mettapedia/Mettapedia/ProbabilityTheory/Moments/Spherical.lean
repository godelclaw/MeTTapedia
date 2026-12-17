import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination

/-!
# Second and fourth moments of uniform directions

We use the surface measure induced by Lebesgue measure. Reflection gives
isotropy of every one-dimensional moment. Polarization and contraction
with the metric then determine the two tensors needed here.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Submodule Metric Finset
open scoped RealInnerProductSpace Pointwise

namespace Mettapedia.ProbabilityTheory.Spherical

section Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def rotate (u : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  u.toHomeomorph.subtype (p := fun x => x ∈ sphere (0 : E) 1)
    (q := fun x => x ∈ sphere (0 : E) 1) (fun x => by
      change x ∈ sphere (0 : E) 1 ↔ u x ∈ sphere (0 : E) 1
      simp)

theorem measurePreserving_rotate (u : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (rotate u) (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(rotate u).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (rotate u).continuous.measurable hs,
    Measure.toSphere_apply' _ ((rotate u).continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let C := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have he : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (rotate u ⁻¹' s)) = u ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨rotate u y, hy, rfl⟩, (map_smul u t (y : E)).symm⟩
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨t, ht, _, ⟨(rotate u).symm y, ?_, rfl⟩, ?_⟩
      · simpa using hy
      · apply u.injective
        change u (t • u.symm (y : E)) = u x
        rwa [map_smul, u.apply_symm_apply]
  rw [he]
  exact u.measurePreserving.measure_preimage_emb
    u.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

end Rotations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev Direction (ι : Type*) [Fintype ι] := sphere (0 : EuclideanSpace ℝ ι) 1

abbrev area (ι : Type*) [Fintype ι] := (volume : Measure (EuclideanSpace ℝ ι)).toSphere

def mean (ι : Type*) [Fintype ι] : C(Direction ι, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ x, f x ∂area ι) / (area ι).real Set.univ
  map_add' f g := by
    simp only [ContinuousMap.add_apply, integral_add (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), add_div]
  map_smul' t f := by
    simp only [ContinuousMap.smul_apply, integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

@[simp] theorem mean_one : mean ι 1 = 1 := by
  let i := Classical.arbitrary ι
  let x : Direction ι := ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
  have hp := isOpen_univ.measure_pos (area ι) (show (Set.univ : Set (Direction ι)).Nonempty from ⟨x, trivial⟩)
  have hn : (area ι).real Set.univ ≠ 0 :=
    (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
  change (∫ _ : Direction ι, (1:ℝ) ∂area ι) / _ = _
  rw [integral_const, smul_eq_mul, mul_one, div_self hn]

def proj (v : EuclideanSpace ℝ ι) : C(Direction ι, ℝ) :=
  ⟨fun x => ⟪v, (x : EuclideanSpace ℝ ι)⟫, continuous_const.inner continuous_subtype_val⟩

def coord (i : ι) := proj (EuclideanSpace.single i 1)

omit [Nonempty ι] in
@[simp] lemma coord_apply (i : ι) (x : Direction ι) :
    coord i x = (x : EuclideanSpace ℝ ι) i := by
  simp [coord, proj, EuclideanSpace.inner_single_left]

omit [Nonempty ι] in
lemma isotropic (i : ι) (v : EuclideanSpace ℝ ι) (k : ℕ) :
    mean ι (proj v ^ k) = ‖v‖ ^ k * mean ι (coord i ^ k) := by
  let w := ‖v‖ • EuclideanSpace.single i (1 : ℝ)
  let u := (ℝ ∙ (w - v))ᗮ.reflection
  have hu : u w = v := reflection_sub (by simp [w, norm_smul])
  have he (x : Direction ι) :
      (proj v ^ k) (rotate u x) = ‖v‖ ^ k * (coord i ^ k) x := by
    simp only [ContinuousMap.pow_apply]
    change ⟪v, u (x : EuclideanSpace ℝ ι)⟫ ^ k =
      ‖v‖ ^ k * ⟪EuclideanSpace.single i 1, (x : EuclideanSpace ℝ ι)⟫ ^ k
    conv_lhs => rw [← hu, u.inner_map_map]
    simp only [w, real_inner_smul_left, mul_pow]
  change (∫ x, (proj v ^ k) x ∂area ι) / _ = ‖v‖ ^ k * ((∫ x, (coord i ^ k) x ∂area ι) / _)
  rw [← (measurePreserving_rotate u).integral_comp
    (rotate u).toMeasurableEquiv.measurableEmbedding (⇑(proj v ^ k))]
  simp_rw [he]
  rw [integral_const_mul, mul_div_assoc]

omit [Nonempty ι] in
lemma unit_sum : ∑ i : ι, coord i ^ 2 = 1 := by
  ext x
  simp only [ContinuousMap.sum_apply, ContinuousMap.pow_apply, coord_apply, ContinuousMap.one_apply,
    ← EuclideanSpace.real_norm_sq_eq]
  simp

section Polarize
omit [Nonempty ι]
variable (i : ι) (u v w z : EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
private lemma proj_add : proj (u + v) = proj u + proj v := by
  ext
  simp [proj, inner_add_left]

omit [DecidableEq ι] in
private lemma proj_sub : proj (u - v) = proj u - proj v := by
  ext
  simp [proj, inner_sub_left]

private lemma second_aux (i : ι) :
    mean ι (proj u * proj v) = ⟪u, v⟫ * mean ι (coord i ^ 2) := by
  have he : (2:ℝ) • (proj u * proj v) =
      proj (u+v)^2 - proj u^2 - proj v^2 := by
    rw [proj_add]
    ext x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply]
    ring
  have h := congrArg (mean ι) he
  rw [map_smul, smul_eq_mul, map_sub, map_sub, isotropic i, isotropic i u, isotropic i v,
    norm_add_sq_real] at h
  linear_combination h/2

private lemma fourth_pair (i : ι) :
    mean ι (proj u ^ 2 * proj v ^ 2) =
      (‖u‖^2 * ‖v‖^2 + 2 * ⟪u, v⟫ ^ 2) * mean ι (coord i ^ 4) / 3 := by
  have he : (12:ℝ) • (proj u ^ 2 * proj v ^ 2) =
      proj (u+v)^4 + proj (u-v)^4 - (2:ℝ) • proj u^4 - (2:ℝ) • proj v^4 := by
    rw [proj_add, proj_sub]
    ext x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply]
    ring
  have h := congrArg (mean ι) he
  simp only [map_smul, smul_eq_mul, map_sub, map_add, isotropic i] at h
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul ‖u+v‖, pow_mul ‖u-v‖,
    norm_add_sq_real, norm_sub_sq_real] at h
  linear_combination h/12

private lemma fourth_mixed (i : ι) :
    mean ι (proj u * proj v * proj w ^ 2) =
      (⟪u,v⟫ * ‖w‖^2 + 2 * ⟪u,w⟫ * ⟪v,w⟫) * mean ι (coord i ^ 4) / 3 := by
  have he : (4:ℝ) • (proj u * proj v * proj w ^ 2) =
      proj (u+v)^2 * proj w^2 - proj (u-v)^2 * proj w^2 := by
    rw [proj_add, proj_sub]
    ext x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply]
    ring
  have h := congrArg (mean ι) he
  rw [map_smul, smul_eq_mul, map_sub, fourth_pair _ _ i, fourth_pair _ _ i,
    norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left] at h
  linear_combination h/4

private lemma fourth_aux (i : ι) :
    mean ι (proj u * proj v * proj w * proj z) =
      (⟪u,v⟫ * ⟪w,z⟫ + ⟪u,w⟫ * ⟪v,z⟫ + ⟪u,z⟫ * ⟪v,w⟫) * mean ι (coord i ^ 4) / 3 := by
  have he : (4:ℝ) • (proj u * proj v * proj w * proj z) =
      proj u * proj v * proj (w+z)^2 - proj u * proj v * proj (w-z)^2 := by
    rw [proj_add, proj_sub]
    ext x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply]
    ring
  have h := congrArg (mean ι) he
  rw [map_smul, smul_eq_mul, map_sub, fourth_mixed _ _ _ i, fourth_mixed _ _ _ i,
    norm_add_sq_real, norm_sub_sq_real, inner_add_right, inner_sub_right,
    inner_add_right, inner_sub_right] at h
  linear_combination h/4

end Polarize

lemma mean_coord_sq (i : ι) : mean ι (coord i ^ 2) = 1 / Fintype.card ι := by
  have he (j : ι) : mean ι (coord j ^ 2) = mean ι (coord i ^ 2) := by
    simpa [coord] using isotropic i (EuclideanSpace.single j 1) 2
  have h := congrArg (mean ι) (unit_sum (ι := ι))
  rw [map_sum, mean_one, sum_congr rfl (fun j _ => he j), sum_const, card_univ, nsmul_eq_mul] at h
  exact (eq_div_iff (by positivity : (Fintype.card ι : ℝ) ≠ 0)).mpr (by rwa [mul_comm])

private lemma mean_coord_fourth (i : ι) :
    mean ι (coord i ^ 4) = 3 / ((Fintype.card ι:ℝ) * (Fintype.card ι + 2)) := by
  have he (j : ι) : mean ι (coord i ^ 2 * coord j ^ 2) =
      mean ι (coord i ^ 4)/3 + if j = i then 2 * mean ι (coord i ^ 4)/3 else 0 := by
    unfold coord
    rw [fourth_pair _ _ i, EuclideanSpace.inner_single_left]
    by_cases h : j = i
    · simp [h, coord]
      ring
    · simp [coord, h, Ne.symm h]
  have h0 := congrArg (fun f => mean ι (coord i ^ 2 * f)) (unit_sum (ι := ι))
  change mean ι (_ * ∑ j : ι, coord j ^ 2) = mean ι (_ * 1) at h0
  rw [mul_one, mean_coord_sq, mul_sum, map_sum] at h0
  simp_rw [he] at h0
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_univ i)] at h0
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  field_simp at h0 ⊢
  linarith

theorem second (u v : EuclideanSpace ℝ ι) :
    mean ι (proj u * proj v) = ⟪u,v⟫ / Fintype.card ι := by
  rw [second_aux u v (Classical.arbitrary ι), mean_coord_sq]
  ring

theorem fourth (u v w z : EuclideanSpace ℝ ι) :
    mean ι (proj u * proj v * proj w * proj z) =
      (⟪u,v⟫ * ⟪w,z⟫ + ⟪u,w⟫ * ⟪v,z⟫ + ⟪u,z⟫ * ⟪v,w⟫) /
        ((Fintype.card ι:ℝ) * (Fintype.card ι + 2)) := by
  rw [fourth_aux u v w z (Classical.arbitrary ι), mean_coord_fourth]
  ring

theorem second_coord (i j : ι) :
    mean ι (coord i * coord j) = (if i = j then 1 else 0) / (Fintype.card ι : ℝ) := by
  simp [coord, second, EuclideanSpace.inner_single_left]

theorem fourth_coord (i j k l : ι) :
    mean ι (coord i * coord j * coord k * coord l) =
     ((if i = j ∧ k = l then 1 else 0) +
      (if i = k ∧ j = l then 1 else 0) +
      (if i = l ∧ j = k then 1 else 0)) /
     ((Fintype.card ι:ℝ) * (Fintype.card ι + 2)) := by
  simp only [coord, fourth, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
  have h (p q : Prop) [Decidable p] [Decidable q] :
      (if q then if p then (1:ℝ) else 0 else 0) = (if p ∧ q then 1 else 0) := by
    by_cases hq : q <;> simp [hq]
  simp
  rw [h, h, h]

theorem mean_quadratic (a : ι → ι → ℝ) :
    mean ι (∑ i, ∑ j, a i j • (coord i * coord j)) =
      (∑ i, a i i) / Fintype.card ι := by
  simp only [map_sum, map_smul, smul_eq_mul, second_coord, ← mul_div_assoc, mul_ite, mul_zero,
    mul_one, ite_div, zero_div, sum_ite_eq, mem_univ, ite_true, sum_div]

/-- Every ordering of the coefficients is allowed. All three pairings
are required even when the four slots are distinguishable. -/
theorem mean_quartic (a : ι → ι → ι → ι → ℝ) :
    mean ι (∑ i, ∑ j, ∑ k, ∑ l, a i j k l • (coord i * coord j * coord k * coord l)) =
      (∑ i, ∑ j, (a i i j j + a i j i j + a i j j i)) /
        ((Fintype.card ι:ℝ) * (Fintype.card ι + 2)) := by
  simp only [map_sum, map_smul, smul_eq_mul, fourth_coord, ← mul_div_assoc, ← sum_div,
    mul_add, mul_ite, mul_zero, mul_one, sum_add_distrib, ite_and]
  simp [sum_ite_irrel]

end Mettapedia.ProbabilityTheory.Spherical
