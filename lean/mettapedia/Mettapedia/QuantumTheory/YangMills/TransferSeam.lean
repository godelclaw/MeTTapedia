import Mettapedia.QuantumTheory.YangMills.TransferTrace
import Mettapedia.ProbabilityTheory.HellingerCycle

/-!
# Changing the length of a cylinder with a seam

For a symmetric nonnegative transfer kernel T, join two arcs of length r
at one endpoint and insert a measure preserving map at the other endpoint.
The resulting integral is the integral of the kernel of T^(2r) on the
graph of the map. A midpoint inequality bounds its square by the product
of the longer twisted integral and the shorter ordinary integral. This
prevents an isolated zero in a scaling limit, even when an estimate based
on the pointwise minimum of the transfer kernel degenerates.

The seam need not commute with the transfer. The argument uses the
pointwise geometric mean of two columns before applying the next steps.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open Mettapedia.ProbabilityTheory.HellingerCycle

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace IntegralKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Overlap of columns with a common first endpoint. -/
def seam (g : X → X) (P : C(X × X, ℝ)) : ℝ :=
  ∫ u, P u * P (u.1, g u.2) ∂μ.prod μ

theorem convolution_power (K : C(X × X, ℝ)) (m n : ℕ) :
    convolution μ (kernelPower μ K m) (kernelPower μ K n) = kernelPower μ K (m+1+n) := by
  ext ⟨x,y⟩
  change (∫ z, kernelPower μ K m (x,z) * column (kernelPower μ K n) y z ∂μ) =
    column (kernelPower μ K (m+1+n)) y x
  rw [← continuousOperator_apply, kernelPower_operator,
    kernelPower_column, kernelPower_column, pow_add _ (m+1) n]
  rfl

theorem kernelPower_nonneg {K : C(X × X, ℝ)} (hp : ∀ u, 0 ≤ K u) (n : ℕ) :
    ∀ u, 0 ≤ kernelPower μ K n u := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rintro ⟨x,y⟩
    rw [kernelPower_succ]
    exact integral_nonneg fun _ => mul_nonneg (hp _) (ih _)

theorem seam_eq (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    {g : X → X} (hg : Continuous g) (n : ℕ) :
    seam μ g (kernelPower μ K n) =
      ∫ y, kernelPower μ K (n+1+n) (y,g y) ∂μ := by
  unfold seam
  rw [integral_prod_symm _ (integrable_continuous_fun _ (by fun_prop)),
      ← convolution_power]
  apply integral_congr_ae
  filter_upwards with y
  change _ = ∫ x, kernelPower μ K n (y,x) * kernelPower μ K n (x,g y) ∂μ
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (· * _) (kernelPower_symmetric μ K hs n x y)

private theorem transpose (A C G : C(X × X, ℝ)) (hs : ∀ x y, A (x,y) = A (y,x)) :
    (∫ u, convolution μ A C u * G u ∂μ.prod μ) =
      ∫ u, C u * convolution μ A G u ∂μ.prod μ := by
  rw [integral_prod_symm _ (integrable_continuous_fun _ (by fun_prop)),
    integral_prod_symm (fun u => C u * _) (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ x, (∫ z, A (x,z) * C (z,y) ∂μ) * G (x,y) ∂μ) =
    ∫ z, C (z,y) * (∫ x, A (z,x) * G (x,y) ∂μ) ∂μ
  simp_rw [← integral_mul_const, ← integral_const_mul]
  have hi : Integrable (fun p : X × X => A p * C (p.2,y) * G (p.1,y)) (μ.prod μ) :=
    integrable_continuous_fun _ (by fun_prop)
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with x
  rw [hs x z]
  ring

private theorem propagate (A P G : C(X × X, ℝ)) (ha : ∀ u, 0 ≤ A u)
    (hp : ∀ u, 0 ≤ P u) (g : X → X)
    (he : ∀ x y, G (x,y) = Real.sqrt (P (x,y)) * Real.sqrt (P (x,g y))) (x y : X) :
    convolution μ A G (x,y) ≤ Real.sqrt (convolution μ A P (x,y)) *
      Real.sqrt (convolution μ A P (x,g y)) := by
  have hh (t : X) : Integrable (fun z => A (x,z) * P (z,t)) μ :=
    integrable_continuous_fun _ (by fun_prop)
  refine le_trans ?_ (observe (fun _ => mul_nonneg (ha _) (hp _))
    (fun _ => mul_nonneg (ha _) (hp _)) (hh y) (hh (g y)))
  change (∫ z, A (x,z) * G (z,y) ∂μ) ≤ _
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  rw [he, Real.sqrt_mul (ha _), Real.sqrt_mul (ha _)]
  linear_combination -(Real.sqrt (P (z,y)) * Real.sqrt (P (z,g y))) * Real.sq_sqrt (ha (x,z))

private theorem mixed_bound (D G B : C(X × X, ℝ)) (hd : ∀ u, 0 ≤ D u)
    (hb : ∀ u, 0 ≤ B u) {g : X → X} (hg : Continuous g)
    (hh : ∀ u : X × X, G u ≤ Real.sqrt (B u) * Real.sqrt (B (u.1,g u.2))) :
    (∫ u, D u * G u ∂μ.prod μ) ≤
      Real.sqrt (seam μ id D) * Real.sqrt (seam μ g B) := by
  have ha : Integrable (fun u => D u * D u) (μ.prod μ) := integrable_continuous_fun _ (by fun_prop)
  have hc : Integrable (fun u => B u * B (u.1,g u.2)) (μ.prod μ) :=
    integrable_continuous_fun _ (by fun_prop)
  refine le_trans ?_ (observe (fun _ => mul_nonneg (hd _) (hd _))
    (fun _ => mul_nonneg (hb _) (hb _)) ha hc)
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro u
  change D u * G u ≤ Real.sqrt (D u * D u) * Real.sqrt (B u * B (u.1,g u.2))
  rw [← sq, Real.sqrt_sq (hd _), Real.sqrt_mul (hb _)]
  exact mul_le_mul_of_nonneg_left (hh u) (hd _)

private def translate (g : X → X) (hg : Continuous g) (P : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun u => P (u.1, g u.2), by fun_prop⟩

omit [CompactSpace X] in
private theorem translated_norm {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ)
    (C : C(X × X, ℝ)) : seam μ id (translate g hg C) = seam μ id C := by
  have h := (MeasurePreserving.id μ).prod hm
  have hh := integral_map (μ := μ.prod μ) h.measurable.aemeasurable
    (show Continuous (fun u => C u * C u) by fun_prop).aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

private theorem midpoint (A C : C(X × X, ℝ)) (hs : ∀ x y, A (x,y) = A (y,x))
    (ha : ∀ u, 0 ≤ A u) (hc : ∀ u, 0 ≤ C u)
    {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ) :
    (seam μ g (convolution μ A C))^2 ≤
      seam μ id C * seam μ g (convolution μ A (convolution μ A C)) := by
  let P := convolution μ A C
  let Q := convolution μ A P
  let G : C(X × X, ℝ) := ⟨fun u => Real.sqrt (P u) * Real.sqrt (P (u.1,g u.2)), by fun_prop⟩
  have hp (u) : 0 ≤ P u := integral_nonneg (fun _ => mul_nonneg (ha _) (hc _))
  have hq (u) : 0 ≤ Q u := integral_nonneg (fun _ => mul_nonneg (ha _) (hp _))
  have hcmp (D : C(X × X, ℝ)) (hd : ∀ u, 0 ≤ D u) :
      (∫ u, convolution μ A D u * G u ∂μ.prod μ) ≤
        Real.sqrt (seam μ id D) * Real.sqrt (seam μ g Q) := by
    rw [transpose μ A D G hs]
    exact mixed_bound μ D _ Q hd hq hg
      (fun u => propagate μ A P G ha hp g (fun _ _ => rfl) u.1 u.2)
  have hm₁ := hcmp C hc
  have hm₂ := hcmp (translate g hg C) (fun _ => hc _)
  rw [translated_norm μ hg hm] at hm₂
  have hle : (∫ u, 2 * (P u * P (u.1,g u.2)) ∂μ.prod μ) ≤
      ∫ u, P u * G u + convolution μ A (translate g hg C) u * G u ∂μ.prod μ := by
    apply integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop))
    rintro ⟨x,y⟩
    change 2 * (P (x,y) * P (x,g y)) ≤ P (x,y) * G (x,y) + P (x,g y) * G (x,y)
    have h₀ : 0 ≤ G (x,y) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h₁ : G (x,y) ^ 2 = P (x,y) * P (x,g y) := by
      change (Real.sqrt _ * Real.sqrt _) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hp _), Real.sq_sqrt (hp _)]
    have h₂ : 2 * G (x,y) ≤ P (x,y) + P (x,g y) := by
      apply le_of_sq_le_sq _ (add_nonneg (hp _) (hp _))
      nlinarith only [h₁, sq_nonneg (P (x,y) - P (x,g y))]
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ h₀]
  rw [integral_const_mul, integral_add (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))] at hle
  have h₁ : 0 ≤ seam μ g P := integral_nonneg (fun _ => mul_nonneg (hp _) (hp _))
  have h₂ : 0 ≤ seam μ id C := integral_nonneg (fun _ => mul_nonneg (hc _) (hc _))
  have h₃ : 0 ≤ seam μ g Q := integral_nonneg (fun _ => mul_nonneg (hq _) (hq _))
  have hh : seam μ g P ≤ Real.sqrt (seam μ id C) * Real.sqrt (seam μ g Q) := by
    change 2 * seam μ g P ≤ (∫ u, P u * G u ∂μ.prod μ) + _ at hle
    change (∫ u, P u * G u ∂μ.prod μ) ≤ _ at hm₁
    linarith only [hle, hm₁, hm₂]
  refine (pow_le_pow_left₀ h₁ hh 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt h₂, Real.sq_sqrt h₃]

/-- At time 2(n+1+r+1), the twisted integral squared is bounded using
the ordinary integral at time 2(n+1) and the twisted integral at
time 2(n+1+2(r+1)). No lower bound on the kernel is required. -/
theorem seam_midpoint (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ u, 0 ≤ K u) {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ)
    (n r : ℕ) :
    (seam μ g (kernelPower μ K (r+1+n)))^2 ≤
      seam μ id (kernelPower μ K n) * seam μ g (kernelPower μ K (r+1+(r+1+n))) := by
  have h := midpoint μ _ _ (kernelPower_symmetric μ K hs r)
    (kernelPower_nonneg μ hp r) (kernelPower_nonneg μ hp n) hg hm
  rwa [convolution_power, convolution_power] at h

end IntegralKernel

namespace WilsonCompact

open IntegralKernel StrongCouplingTransferGap.WilsonFinite

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {d L : ℕ}

/-- Wilson cylinder in spatial dimension d with 2(n+1) time bonds. The last
slice is the transform g of the first slice. The two spatial half-weights
at the join are those of the respective slices. -/
def seamPartition (g : State E d L → State E d L) (ψ : E → ℝ)
    (hψ : Continuous ψ) (β : ℝ) (n : ℕ) : ℝ :=
  ∫ y, kernelPower (sliceMeasure ν₀ d L) (kernel ν₀ ψ hψ β) (n+1+n) (y,g y)
    ∂sliceMeasure ν₀ d L

/-- At the identity seam the ordinary periodic lattice integral is recovered. -/
theorem seamPartition_id (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (n T : ℕ) (ht : T+3 = 2*(n+1)) :
    seamPartition (d := d) (L := L) ν₀ id ψ hψ β n = partition ν₀ d L ψ β T := by
  have hs := kernel_symmetric (d := d) (L := L) ν₀ ψ hψ β hclass hinv hν
  unfold seamPartition
  rw [← seam_eq _ _ hs continuous_id, partition_cycle ν₀ d L ψ hψ β T n ht]
  apply integral_congr_ae
  filter_upwards with ⟨x,y⟩
  simp only [ContinuousMap.one_apply, one_mul, id_eq]
  rw [kernelPower_symmetric _ _ hs n y x]

/-- Comparison for the actual compact-group Wilson transfer. -/
theorem seamPartition_midpoint (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (g : State E d L → State E d L)
    (hg : Continuous g) (hm : MeasurePreserving g (sliceMeasure ν₀ d L) (sliceMeasure ν₀ d L))
    (n r : ℕ) :
    (seamPartition ν₀ g ψ hψ β (r+1+n))^2 ≤
      seamPartition (d := d) (L := L) ν₀ id ψ hψ β n *
        seamPartition ν₀ g ψ hψ β (r+1+(r+1+n)) := by
  have hs := kernel_symmetric (d := d) (L := L) ν₀ ψ hψ β hclass hinv hν
  obtain ⟨a,ha,hk⟩ := kernel_uniformly_positive (d := d) (L := L) ν₀ ψ hψ β
  have hh := seam_midpoint _ _ hs (fun u => ha.le.trans (hk u.1 u.2)) hg hm n r
  rwa [seam_eq _ _ hs hg, seam_eq _ _ hs continuous_id, seam_eq _ _ hs hg] at hh

/-- Spatial seams can be applied together. The choice of seam uses
coordinate zero as the tail of each modified link. -/
def spatialSeam (h : Fin d → E) (x : State E d L) : State E d L :=
  fun l => if l.1 l.2 = 0 then h l.2 * x l else x l

theorem spatialSeam_midpoint (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (h : Fin d → E) (hh : ∀ i, ν₀.map (h i * ·) = ν₀)
    (n r : ℕ) :
    (seamPartition (L := L) ν₀ (spatialSeam h) ψ hψ β (r+1+n))^2 ≤
      seamPartition (d := d) (L := L) ν₀ id ψ hψ β n *
        seamPartition (L := L) ν₀ (spatialSeam h) ψ hψ β (r+1+(r+1+n)) := by
  refine seamPartition_midpoint ν₀ ψ hψ β hclass hinv hν _ ?_ ?_ n r
  · apply continuous_pi
    intro l
    unfold spatialSeam
    split <;> fun_prop
  · let f (l : StrongCouplingCrossing.Link d L) (u : E) :=
      if l.1 l.2 = 0 then h l.2 * u else u
    have hf (l) : MeasurePreserving (f l) ν₀ ν₀ := by
      by_cases hl : l.1 l.2 = 0
      · simp only [f, hl, ite_true]
        exact ⟨(continuous_const.mul continuous_id).measurable, hh l.2⟩
      · simp only [f, hl, ite_false]
        exact MeasurePreserving.id _
    exact measurePreserving_pi (fun _ => ν₀) (fun _ => ν₀) hf

end WilsonCompact

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap
