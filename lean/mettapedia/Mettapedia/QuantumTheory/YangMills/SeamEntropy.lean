import Mettapedia.QuantumTheory.YangMills.TransferSeam

/-!
# Length dependence of a transfer integral with a seam

Cut a bridge at several successive times. Reversing the relative lengths
of the two pieces across a short central step gains twice that step.
The log cost is a difference of entropies of consecutive cuts. Summing
leaves only the ordinary traces at the two ends of the interval of cuts.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

namespace Bridge

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] in
theorem positive_mass {u : X → ℝ} (hu : Continuous u) (hp : ∀ x, 0 < u x) :
    0 < ∫ x, u x ∂μ := by
  have := Measure.nonempty_of_neZero μ
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hu.continuousOn
  have h := integral_mono (μ := μ) (integrable_const (u x))
    (integrable_continuous_fun _ hu) (fun y => hx (Set.mem_univ y))
  exact lt_of_lt_of_le (b := ∫ _ : X, u x ∂μ) (by simpa using hp x) h

omit [SecondCountableTopology X] in
theorem log_ratio_le {u v F : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hc : Continuous F) (hp : ∀ x, 0 < u x) (hq : ∀ x, 0 < v x)
    (he : ∀ x, F x = Real.log (v x) - Real.log (u x)) :
    (∫ x, u x * F x ∂μ) ≤
      (∫ x, u x ∂μ) * (Real.log (∫ x, v x ∂μ) - Real.log (∫ x, u x ∂μ)) := by
  let m := ∫ x, u x ∂μ
  let n := ∫ x, v x ∂μ
  have hm : 0 < m := positive_mass μ hu hp
  have hn : 0 < n := positive_mass μ hv hq
  have h : (∫ x, u x * F x ∂μ) ≤ ∫ x, (m / n) * v x -
      u x * (1 + (Real.log m - Real.log n)) ∂μ := by
    refine integral_mono (integrable_continuous_fun _ (hu.mul hc))
      (integrable_continuous_fun _ (by fun_prop)) ?_
    intro x
    have hu' := hp x
    have hv' := hq x
    have hb := Real.log_le_sub_one_of_pos (show 0 < (m / n) * v x / u x by positivity)
    rw [Real.log_div (by positivity) hu'.ne', Real.log_mul (by positivity) hv'.ne',
      Real.log_div hm.ne' hn.ne'] at hb
    have h' := (le_div_iff₀ hu').mp (show
        Real.log m - Real.log n + Real.log (v x) - Real.log (u x) + 1 ≤
        m / n * v x / u x by linarith only [hb])
    change u x * F x ≤ _
    rw [he x]
    linarith only [h']
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)), integral_const_mul, integral_mul_const] at h
  change _ ≤ m / n * n - m * _ at h
  rw [div_mul_cancel₀ _ hn.ne'] at h
  change _ ≤ m * (Real.log n - Real.log m)
  linarith only [h]

private def balance (f g : C(X × X, ℝ)) : ℝ :=
  ∫ u, f u * g u * (Real.log (f u) - Real.log (g u)) ∂μ.prod μ

private theorem balance_le (f g : C(X × X, ℝ)) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    balance μ f g ≤ (∫ x, f x * g x ∂μ.prod μ) *
      (Real.log (∫ x, f x * f x ∂μ.prod μ) - Real.log (∫ x, f x * g x ∂μ.prod μ)) := by
  refine log_ratio_le _ (by fun_prop) (by fun_prop)
    ((f.continuous.log (fun x => (hf x).ne')).sub (g.continuous.log (fun x => (hg x).ne')))
    (fun x => mul_pos (hf x) (hg x)) (fun x => mul_pos (hf x) (hf x)) ?_
  intro x
  rw [Real.log_mul (hf x).ne' (hf x).ne', Real.log_mul (hf x).ne' (hg x).ne']
  ring


private def edge (A f g : C(X × X, ℝ)) : C(X × X × X, ℝ) :=
  ⟨fun p => f (p.2.1,p.1) * (A p.2 * g (p.2.2,p.1)), by fun_prop⟩

private theorem left (A f g : C(X × X, ℝ)) (F : X × X → ℝ) (hc : Continuous F) :
    (∫ p, edge A f g p * F (p.2.1,p.1) ∂μ.prod (μ.prod μ)) =
      ∫ p, f p * convolution μ A g p * F p ∂μ.prod μ := by
  rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop)),
    integral_prod_symm (fun p => f p * convolution μ A g p * F p) (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ z, f (x,y) * (A (x,z) * g (z,y)) * F (x,y) ∂μ) = _
  rw [integral_mul_const, integral_const_mul]
  rfl

private theorem right (A f g : C(X × X, ℝ)) (hs : ∀ x z, A (x,z) = A (z,x))
    (F : X × X → ℝ) (hc : Continuous F) :
    (∫ p, edge A f g p * F (p.2.2,p.1) ∂μ.prod (μ.prod μ)) =
      ∫ p, convolution μ A f p * g p * F p ∂μ.prod μ := by
  rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop)),
    integral_prod_symm (fun p => convolution μ A f p * g p * F p) (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_prod_symm _ (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with z
  change _ = (∫ x, A (z,x) * f (x,y) ∂μ) * g (z,y) * F (z,y)
  rw [← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  change f (x,y) * (A (x,z) * g (z,y)) * F (z,y) = _
  rw [hs]
  ring

private theorem mass (A f g : C(X × X, ℝ)) :
    (∫ p, edge A f g p ∂μ.prod (μ.prod μ)) =
      ∫ p, f p * convolution μ A g p ∂μ.prod μ := by
  simpa only [mul_one] using left μ A f g (fun _ => 1) continuous_const

private theorem edge_step (A f g b c : C(X × X, ℝ)) (hs : ∀ x z, A (x,z) = A (z,x))
    (ha : ∀ u, 0 < A u) (hf : ∀ u, 0 < f u) (hg : ∀ u, 0 < g u)
    (hb : ∀ u, 0 < b u) (hc : ∀ u, 0 < c u)
    (eb : convolution μ A f = b) (ec : convolution μ A g = c) :
    balance μ b g - balance μ f c ≤
      (∫ p, f p * c p ∂μ.prod μ) * (Real.log (∫ p, c p * convolution μ A b p ∂μ.prod μ) -
        Real.log (∫ p, f p * c p ∂μ.prod μ)) := by
  let L := fun p => Real.log (f p) - Real.log (c p)
  let R := fun p => Real.log (b p) - Real.log (g p)
  have hl : Continuous L := (f.continuous.log (fun x => (hf x).ne')).sub
    (c.continuous.log (fun x => (hc x).ne'))
  have hr : Continuous R := (b.continuous.log (fun x => (hb x).ne')).sub
    (g.continuous.log (fun x => (hg x).ne'))
  have h := log_ratio_le (μ.prod (μ.prod μ)) (edge A f g).continuous (edge A c b).continuous
    (show Continuous (fun p : X × X × X => R (p.2.2,p.1) - L (p.2.1,p.1)) by fun_prop)
    (fun p => mul_pos (hf _) (mul_pos (ha _) (hg _)))
    (fun p => mul_pos (hc _) (mul_pos (ha _) (hb _))) (by
      rintro ⟨u,x,z⟩
      change R (z,u) - L (x,u) = Real.log (c (x,u) * (A (x,z) * b (z,u))) -
        Real.log (f (x,u) * (A (x,z) * g (z,u)))
      rw [Real.log_mul (hc _).ne' (mul_pos (ha _) (hb _)).ne',
        Real.log_mul (ha _).ne' (hb _).ne', Real.log_mul (hf _).ne' (mul_pos (ha _) (hg _)).ne',
        Real.log_mul (ha _).ne' (hg _).ne']
      unfold L R
      ring)
  -- Compare the original edge with its reversed cut.
  simp_rw [mul_sub] at h
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)), left μ A f g L hl, right μ A f g hs R hr,
    mass, mass, eb, ec, ← mul_sub] at h
  exact h

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem balance_neg (f g : C(X × X, ℝ)) : balance μ g f = -balance μ f g := by
  unfold balance
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem telescope (A : C(X × X, ℝ)) (hs : ∀ x z, A (x,z) = A (z,x))
    (ha : ∀ u, 0 < A u) (f g : ℕ → C(X × X, ℝ))
    (hf : ∀ i u, 0 < f i u) (hg : ∀ i u, 0 < g i u)
    (ef : ∀ i, convolution μ A (f i) = f (i+1))
    (eg : ∀ i, convolution μ A (g i) = g (i+1))
    (n : ℕ) {J J' : ℝ}
    (h : ∀ i j, i + j = 2 * n → (∫ x, f i x * g j x ∂μ.prod μ) = J)
    (h' : ∀ i j, i + j = 2 * (n+1) → (∫ x, f i x * g j x ∂μ.prod μ) = J')
    (norm : (∫ x, g 0 x * g 0 x ∂μ.prod μ) = ∫ x, f 0 x * f 0 x ∂μ.prod μ) :
    (n+1 : ℝ) * Real.log J ≤ (n : ℝ) * Real.log J' +
      Real.log (∫ x, f 0 x * f 0 x ∂μ.prod μ) := by
  have move (i : ℕ) (hi : i ≤ 2*n) :
      balance μ (f i) (g (2*n-i)) - balance μ (f 0) (g (2*n)) ≤
        i * (J * (Real.log J' - Real.log J)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let j := 2*n-(i+1)
      have s := edge_step μ A (f i) (g j) (f (i+1)) (g (j+1)) hs ha
        (hf i) (hg j) (hf _) (hg _) (ef _) (eg _)
      rw [ef, h _ _ (by unfold j; omega)] at s
      have hh : (∫ p, g (j+1) p * f (i+1+1) p ∂μ.prod μ) = J' := by
        simpa only [mul_comm] using h' (i+1+1) (j+1) (by unfold j; omega)
      rw [hh, show j+1 = 2*n-i by unfold j; omega] at s
      rw [Nat.cast_succ]
      change balance μ _ (g j) - _ ≤ _
      linarith only [s, ih (by omega)]
  have he := move (2*n) le_rfl
  rw [Nat.sub_self, Nat.cast_mul, Nat.cast_ofNat] at he
  have h₀ := balance_le μ (f 0) (g (2*n)) (hf 0) (hg _)
  rw [h _ _ (by omega)] at h₀
  have h₁ := balance_le μ (g 0) (f (2*n)) (hg 0) (hf _)
  have he' : (∫ p, g 0 p * f (2*n) p ∂μ.prod μ) = J := by
    simpa only [mul_comm] using h (2*n) 0 (by omega)
  rw [balance_neg, norm, he'] at h₁
  have hp : 0 < J := h 0 (2*n) (by omega) ▸
    positive_mass (μ.prod μ) (by fun_prop) (fun u => mul_pos (hf 0 u) (hg (2*n) u))
  apply le_of_mul_le_mul_left _ hp
  linarith only [he, h₀, h₁]

private def moved (g : X → X) (hg : Continuous g) (P : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => P (p.1,g p.2), by fun_prop⟩

omit [CompactSpace X] in
private theorem norm_moved {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ)
    (P : C(X × X, ℝ)) :
    (∫ p, moved g hg P p * moved g hg P p ∂μ.prod μ) = ∫ p, P p * P p ∂μ.prod μ := by
  have h := (MeasurePreserving.id μ).prod hm
  have hh := integral_map (μ := μ.prod μ) h.measurable.aemeasurable
    (show Continuous (fun p => P p * P p) by fun_prop).aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

private theorem cut (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    {g : X → X} (hg : Continuous g) (i j k : ℕ) (h : i + j = 2*k) :
    (∫ p, kernelPower μ K i p * moved g hg (kernelPower μ K j) p ∂μ.prod μ) =
      seam μ g (kernelPower μ K k) := by
  rw [seam_eq _ _ hs hg, show k+1+k = i+1+j by omega, ← convolution_power,
    integral_prod_symm _ (integrable_continuous_fun _ (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  change _ = ∫ x, kernelPower μ K i (y,x) * kernelPower μ K j (x,g y) ∂μ
  apply integral_congr_ae
  filter_upwards with x
  rw [kernelPower_symmetric μ K hs i y x]
  rfl

end Bridge

open Bridge

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem kernelPower_pos {K : C(X × X, ℝ)} (hp : ∀ u, 0 < K u) (n : ℕ) :
    ∀ u, 0 < kernelPower μ K n u := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rintro ⟨x,y⟩
    rw [kernelPower_succ]
    exact positive_mass μ (by fun_prop) (fun _ => mul_pos (hp _) (ih _))

/-- The short ordinary period is 2(a+1). The changes of length have size
2(r+1). The seam can be any continuous measure-preserving map. -/
theorem seam_adjacent (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ u, 0 < K u) {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ)
    (a r n : ℕ) :
    (n+1 : ℝ) * Real.log (seam μ g (kernelPower μ K (a+n*(r+1)))) ≤
      (n : ℝ) * Real.log (seam μ g (kernelPower μ K (a+(n+1)*(r+1)))) +
        Real.log (seam μ id (kernelPower μ K a)) := by
  let f := fun i : ℕ => kernelPower μ K (a+i*(r+1))
  have ef (i : ℕ) : convolution μ (kernelPower μ K r) (f i) = f (i+1) := by
    unfold f
    rw [convolution_power]
    congr 1
    ring
  have h (k i j : ℕ) (e : i+j=2*k) :
      (∫ p, f i p * moved g hg (f j) p ∂μ.prod μ) =
        seam μ g (kernelPower μ K (a+k*(r+1))) := by
    refine cut μ K hs hg (a+i*(r+1)) (a+j*(r+1)) _ ?_
    linear_combination (r+1)*e
  have hc := telescope μ (kernelPower μ K r) (kernelPower_symmetric μ K hs r)
    (kernelPower_pos μ hp r) f (fun i => moved g hg (f i))
    (fun _ => kernelPower_pos μ hp _) (fun _ _ => kernelPower_pos μ hp _ _) ef (by
      intro i
      rw [← ef]
      rfl) n (h n) (h (n+1)) (norm_moved μ hg hm _)
  simpa only [f, Nat.zero_mul, Nat.add_zero, seam, id_eq, Prod.mk.eta] using hc

/-- Linear interpolation between the ordinary log trace at the base length
and a twisted log trace at any later length, for all intermediate periods
on the same mesh. In particular the loss in using the next mesh point tends
to zero in relative log units. -/
theorem seam_interpolate (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ u, 0 < K u) {g : X → X} (hg : Continuous g) (hm : MeasurePreserving g μ μ)
    (a r m n : ℕ) (hmn : m ≤ n) :
    (n : ℝ) * (Real.log (seam μ g (kernelPower μ K (a+m*(r+1)))) -
        Real.log (seam μ id (kernelPower μ K a))) ≤
      (m : ℝ) * (Real.log (seam μ g (kernelPower μ K (a+n*(r+1)))) -
        Real.log (seam μ id (kernelPower μ K a))) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h := seam_adjacent μ K hs hp hg hm a r n
    by_cases hn : n = 0
    · subst n
      have e : m = 0 := by omega
      subst m
      simpa only [Nat.cast_zero, Nat.cast_one, zero_add, one_mul, zero_mul,
        sub_nonpos] using h
    · have hp' : 0 < (n : ℝ) := by positivity
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ hp'
      linarith only [mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ n+1 by positivity),
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact

open IntegralKernel StrongCouplingTransferGap.WilsonFinite

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {d L : ℕ}

/-- Interpolate the actual compact-group Wilson cylinders at even time lengths
2(a+1), 2(a+1+m), 2(a+1+n). Only the first is required with identity seam. -/
theorem seamPartition_interpolate (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (g : State E d L → State E d L)
    (hg : Continuous g) (hm : MeasurePreserving g (sliceMeasure ν₀ d L) (sliceMeasure ν₀ d L))
    (a m n : ℕ) (hmn : m ≤ n) :
    (n : ℝ) * (Real.log (seamPartition ν₀ g ψ hψ β (a+m)) -
        Real.log (seamPartition (d := d) (L := L) ν₀ id ψ hψ β a)) ≤
      (m : ℝ) * (Real.log (seamPartition ν₀ g ψ hψ β (a+n)) -
        Real.log (seamPartition (d := d) (L := L) ν₀ id ψ hψ β a)) := by
  have hs := kernel_symmetric (d := d) (L := L) ν₀ ψ hψ β hclass hinv hν
  obtain ⟨b,hb,hk⟩ := kernel_uniformly_positive (d := d) (L := L) ν₀ ψ hψ β
  have h := seam_interpolate _ _ hs (fun u => hb.trans_le (hk u.1 u.2)) hg hm a 0 m n hmn
  simpa only [Nat.zero_add, mul_one, seam_eq _ _ hs hg, seam_eq _ _ hs continuous_id,
    seamPartition] using h

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact
