/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonErasureCut
import Mettapedia.QuantumTheory.YangMills.SU2WilsonOutgoingInfluence
import Mettapedia.Analysis.PolynomialCutoff
import Mettapedia.ProbabilityTheory.CutoffAvoidance
import Mathlib.Topology.TietzeExtension

/-!
# Local comparison of literal Wilson cut partitions

A detour can be split into one-link increments. Continuous local
increments known only on the common cut support admit extensions
with the same supports and amplitude bounds. Their contribution to
a conditional likelihood ratio is bounded by the terms incident to
the free cavity. The comparison uses the same exterior weight on both
integrals.

A chord bound around a reference field also gives a finite-cavity Haar
entropy estimate with the reference cost retained. It applies to a
ratio of the two literal cavity partitions. A quadratic lower comparison
of the perturbed cost absorbs a linear source force at the same reference.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology BigOperators
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonErasureCutRestoration

open WilsonErasureDetour
open WilsonPinnedIntegral (orderedPrefix orderedPrefix_zero orderedPrefix_card orderedPrefix_succ)
open WilsonLocalResponse (DependsOn)

/-- Enlarging a prefix by one selected link changes just that physical
link in the completed field. The paths are evaluated at the same input. -/
theorem complete_insert_agree_off {n : ℕ} {E : Type*} [Group E]
    (seed : Parity) (D : Finset (CurrentLink n)) (l : CurrentLink n)
    (hD : ∀ k ∈ insert l D, seedMask seed k) (U : CurrentLink n → E)
    {k : CurrentLink n} (hk : k ≠ l) :
    complete seed (insert l D) hD U k =
      complete seed D (fun q hq ↦ hD q (mem_insert_of_mem hq)) U k := by
  apply complete_agreeOn_readClosure seed hD _ (S := {k})
  · intro x hx
    have he : x = k := mem_singleton.mp hx
    subst x
    simp [hk]
  · intro q _
    rfl
  · exact mem_singleton_self k

/-- A coefficient is unchanged by a detour step outside its support.
Its increment otherwise needs only the earlier detour read closure. -/
theorem complete_increment_local {n : ℕ} {E : Type*} [Group E]
    (seed : Parity) (D : Finset (CurrentLink n)) (l : CurrentLink n)
    (hD : ∀ k ∈ insert l D, seedMask seed k)
    {S : Finset (CurrentLink n)} {F : (CurrentLink n → E) → ℝ}
    (hF : DependsOn S F) :
    let d (U : CurrentLink n → E) :=
      F (complete seed D (fun k hk ↦ hD k (mem_insert_of_mem hk)) U) -
        F (complete seed (insert l D) hD U)
    DependsOn (readClosure seed S) d ∧ (l ∉ S → ∀ U, d U = 0) := by
  intro d
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hlocal (T : Finset (CurrentLink n)) (hT : ∀ k ∈ T, seedMask seed k) :
        F (complete seed T hT x) = F (complete seed T hT y) :=
      hF _ _ (complete_agreeOn_readClosure seed hT hT (fun _ _ ↦ Iff.rfl) hxy)
    dsimp only [d]
    rw [hlocal, hlocal]
  · intro hl U
    dsimp only [d]
    rw [sub_eq_zero]
    exact hF _ _ fun k hk ↦ (complete_insert_agree_off seed D l hD U
      (fun he ↦ hl (he ▸ hk))).symm

/-- The signed log change of a physical detour is exactly the sum of
successive one-link changes, for any fixed order of the erased links. -/
theorem complete_log_difference_eq_sum {n : ℕ} {E : Type*} [Group E]
    (seed : Parity) (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (e : D ≃ Fin (Fintype.card D)) (H : (CurrentLink n → E) → ℝ)
    (U : CurrentLink n → E) :
    let F (A : Finset D) :=
      H (complete seed (A.image Subtype.val) (fun l hl ↦ hD l (by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hl
        exact x.prop)) U)
    H U - H (complete seed D hD U) =
      ∑ i : Fin (Fintype.card D),
        (F (orderedPrefix e i.val) - F (orderedPrefix e (i.val + 1))) := by
  intro F
  have h := WilsonPinnedIntegral.sum_ordered_increments e (fun A ↦ -F A)
  simp only [orderedPrefix_succ, neg_sub_neg] at h ⊢
  rw [h]
  have hfull : F univ = H (complete seed D hD U) := by
    unfold F
    congr 1
    funext l
    apply complete_agreeOn_readClosure seed _ hD (S := {l})
    · simp
    · intro _ _
      rfl
    · exact mem_singleton_self l
  have hempty : F ∅ = H U := by
    simp only [F, image_empty]
    congr 1
  rw [hfull, hempty]

section Extension

variable {I E : Type*} [TopologicalSpace E] [CompactSpace E] [T2Space E]

/-- Extending a coefficient from a compact cut domain preserves its
declared support and its absolute bound. -/
theorem exists_supported_extension (K : Set (I → E)) (hK : IsClosed K)
    (S : Finset I) (f : C(K, ℝ)) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ x, |f x| ≤ a)
    (hread : ∀ x y : K, (∀ i ∈ S, x.val i = y.val i) → f x = f y) :
    ∃ F : C((I → E), ℝ), DependsOn S F ∧
      (∀ x : K, F x.val = f x) ∧ ∀ x, |F x| ≤ a := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let π : C(K, S → E) := ⟨fun x i ↦ x.val i, continuous_pi fun i ↦
    (continuous_apply (i : I)).comp continuous_subtype_val⟩
  let q (x : K) : Set.range π := ⟨π x, x, rfl⟩
  have hq : Function.Surjective q := fun x ↦ by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, Subtype.ext hy⟩
  have hqc : Continuous q := π.continuous.subtype_mk _
  let f₀ (x : Set.range π) : ℝ := f (Classical.choose x.property)
  have he (x : K) : f₀ (q x) = f x := by
    apply hread
    intro i hi
    exact congrFun (Classical.choose_spec (q x).property) ⟨i, hi⟩
  have hc : Continuous f₀ := (Topology.IsQuotientMap.of_surjective_continuous hq hqc).continuous_iff.mpr
    (show Continuous (f₀ ∘ q) by rw [show f₀ ∘ q = f from funext he]; exact f.continuous)
  have hclosed : IsClosed (Set.range π) := isCompact_range π.continuous |>.isClosed
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hclosed ⟨f₀, hc⟩
  let g' (x : S → E) := max (-a) (min a (g x))
  have hg' : Continuous g' := continuous_const.max (continuous_const.min g.continuous)
  let F (x : I → E) := g' (fun i ↦ x i)
  refine ⟨⟨F, hg'.comp (continuous_pi fun i ↦ continuous_apply (i : I))⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    exact congrArg g' (funext fun i ↦ hxy i i.prop)
  · intro x
    have hx : g (π x) = f x := (congrArg (fun k : C(Set.range π, ℝ) ↦ k (q x)) hg).trans (he x)
    change max (-a) (min a (g (π x))) = f x
    rw [hx, min_eq_right (abs_le.mp (hbound x)).2, max_eq_right (abs_le.mp (hbound x)).1]
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self ha) (min_le_left _ _)⟩

/-- Only coefficients whose reads meet the free set contribute to its
conditional log oscillation. A summable expansion may be extended term
by term, including the tails of the complete reference. -/
theorem exists_extension_local_oscillation {L : Type*}
    (K : Set (I → E)) (hK : IsClosed K) (S : L → Finset I)
    (f : L → C(K, ℝ)) (a : L → ℝ) (ha : Summable a)
    (ha₀ : ∀ l, 0 ≤ a l) (hbound : ∀ l x, |f l x| ≤ a l)
    (hread : ∀ l, ∀ x y : K, (∀ i ∈ S l, x.val i = y.val i) → f l x = f l y) :
    ∃ F : C((I → E), ℝ), (∀ x : K, F x.val = ∑' l, f l x) ∧
      ∀ (P : Finset I) (x y : I → E), (∀ i ∉ P, x i = y i) →
        |F x - F y| ≤ ∑' l, if Disjoint (S l) P then 0 else 2 * a l := by
  choose g hgRead hgUse hgBound using fun l ↦
    exists_supported_extension K hK (S l) (f l) (ha₀ l) (hbound l) (hread l)
  let F : C((I → E), ℝ) := ⟨fun x ↦ ∑' l, g l x,
    continuous_tsum (fun l ↦ (g l).continuous) ha
      (fun l x ↦ by simpa only [Real.norm_eq_abs] using hgBound l x)⟩
  refine ⟨F, fun x ↦ tsum_congr (fun l ↦ hgUse l x), ?_⟩
  intro P x y hxy
  let w (l : L) := if Disjoint (S l) P then 0 else 2 * a l
  have hw : Summable w := (ha.mul_left 2).of_nonneg_of_le (fun l ↦ by
    by_cases h : Disjoint (S l) P <;> simp [w, h, ha₀ l])
    (fun l ↦ by by_cases h : Disjoint (S l) P <;> simp [w, h, ha₀ l])
  have hd (l : L) : ‖g l x - g l y‖ ≤ w l := by
    by_cases h : Disjoint (S l) P
    · rw [hgRead l x y (fun i hi ↦ hxy i (fun hp ↦ disjoint_left.mp h hi hp))]
      simp [w, h]
    · simpa only [Real.norm_eq_abs, w, ite_eq_right h, two_mul] using
        (abs_sub (g l x) (g l y)).trans (add_le_add (hgBound l x) (hgBound l y))
  have hgSum (z : I → E) : Summable (fun l ↦ g l z) :=
    ha.of_norm_bounded fun l ↦ by simpa only [Real.norm_eq_abs] using hgBound l z
  change |(∑' l, g l x) - ∑' l, g l y| ≤ ∑' l, w l
  rw [← (hgSum x).tsum_sub (hgSum y), ← Real.norm_eq_abs]
  have hnorm : Summable (fun l ↦ ‖g l x - g l y‖) :=
    hw.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hd hw)

end Extension

section HaarEntropy

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration.Thermal
open SU2WilsonOutgoingInfluence

private lemma haar_partition_lower_of_chord_bound {ι : Type*} [Fintype ι]
    (A : C((ι → SU2), ℝ)) (q : ι → SU2) {m L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x, A x ≤ m + L * ∑ i, ‖quaternion (x i) - quaternion (q i)‖) :
    Real.exp (-m) * (Real.exp (-(5 / 2)) / (1 + L) ^ 16) ^ Fintype.card ι ≤
      ∫ x, Real.exp (-A x) := by
  let k := (1 + L) ^ 2
  let d (i : ι) (v : SU2) := ‖quaternion v - quaternion (q i)‖
  let f (i : ι) (v : SU2) := Real.exp (-(k / 2) * d i v ^ 2)
  have hL1 : 0 < 1 + L := by linarith only [hL]
  have hk : 1 ≤ k := by dsimp [k]; nlinarith only [hL, sq_nonneg L]
  have hy (i : ι) (v : SU2) : L * d i v ≤ k / 2 * d i v ^ 2 + 1 / 2 := by
    dsimp [k]
    nlinarith only [sq_nonneg ((1 + L) * d i v - 1), show 0 ≤ d i v from norm_nonneg _]
  have hb (x : ι → SU2) : A x ≤ m + (Fintype.card ι : ℝ) / 2 +
      ∑ i, k / 2 * d i (x i) ^ 2 := by
    apply (hA x).trans
    rw [mul_sum]
    have h := Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ => hy i (x i))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    linarith only [h]
  have hpoint (x : ι → SU2) :
      Real.exp (-m - (Fintype.card ι : ℝ) / 2) * ∏ i, f i (x i) ≤ Real.exp (-A x) := by
    simp only [f, ← Real.exp_sum, ← Real.exp_add, neg_mul, sum_neg_distrib]
    exact Real.exp_le_exp.mpr (by linarith only [hb x])
  have hprod : (∫ x : ι → SU2, ∏ i, f i (x i)) = laplace k ^ Fintype.card ι := by
    rw [integral_fintype_prod_volume_eq_prod]
    have hf (i : ι) : (∫ v : SU2, f i v) = laplace k := by
      have htwo : 2 * (k / 2) = k := by ring
      simpa only [f, d, htwo] using
        integral_chord_eq_laplace (k / 2) (q i)
    simp only [hf, prod_const, card_univ]
  have hlower : Real.exp (-m - (Fintype.card ι : ℝ) / 2) * laplace k ^ Fintype.card ι ≤
      ∫ x, Real.exp (-A x) := by
    rw [← hprod, ← integral_const_mul]
    refine integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ ?_)
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)) hpoint
    change Continuous (fun x : ι → SU2 =>
      Real.exp (-m - (Fintype.card ι : ℝ) / 2) * ∏ i, f i (x i))
    dsimp [f, d]
    fun_prop
  have hone : Real.exp (-2) ≤ laplace 1 := by
    calc
      _ = ∫ _ : SU2, Real.exp (-2) := by simp
      _ ≤ _ := by
        unfold laplace
        apply integral_mono (integrable_const _)
          (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
        intro v
        exact Real.exp_le_exp.mpr (by linarith only [(SU2WilsonBlockIntegration.potential_bounds v).2])
  have hradial : Real.exp (-2) / (1 + L) ^ 16 ≤ laplace k := by
    apply (div_le_iff₀ (pow_pos hL1 _)).mpr
    have h := laplace_le_ratio_pow_mul (by norm_num : (0 : ℝ) < 1) hk
    have he : k ^ 8 = (1 + L) ^ 16 := by
      dsimp [k]
      rw [← pow_mul]
    exact (hone.trans (by simpa only [div_one, he] using h)).trans_eq (mul_comm _ _)
  have hconst : Real.exp (-(5 / 2)) / (1 + L) ^ 16 =
      Real.exp (-(1 / 2)) * (Real.exp (-2) / (1 + L) ^ 16) := by
    rw [← mul_div_assoc, ← Real.exp_add]
    norm_num
  apply le_trans _ hlower
  rw [hconst, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  have he : -m + (Fintype.card ι : ℝ) * -(1 / 2) = -m - (Fintype.card ι : ℝ) / 2 := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (pow_pos hL1 _).le) hradial _)
    (Real.exp_pos _).le

/-- Bound a log ratio on the same finite Haar cavity by the two energy
levels and an explicit entropy per integrated link. The costs can include
any field-dependent induced source in both partitions. -/
theorem log_haar_partition_ratio_le_of_chord_bound {ι : Type*} [Fintype ι]
    (A B : C((ι → SU2), ℝ)) (q : ι → SU2) {a b L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x, A x ≤ a + L * ∑ i, ‖quaternion (x i) - quaternion (q i)‖)
    (hB : ∀ x, b ≤ B x) :
    Real.log ((∫ x, Real.exp (-B x)) / (∫ x, Real.exp (-A x))) ≤
      a - b + (Fintype.card ι : ℝ) * (5 / 2 + 16 * Real.log (1 + L)) := by
  have hL1 : 0 < 1 + L := by linarith only [hL]
  have hlower := haar_partition_lower_of_chord_bound A q hL hA
  have hlo : 0 < Real.exp (-a) * (Real.exp (-(5 / 2)) / (1 + L) ^ 16) ^ Fintype.card ι :=
    mul_pos (Real.exp_pos _) (pow_pos (div_pos (Real.exp_pos _) (pow_pos hL1 _)) _)
  have hposA := hlo.trans_le hlower
  have hposB : 0 < ∫ x, Real.exp (-B x) := WilsonBlockElimination.partition_pos volume
    ⟨fun x => Real.exp (-B x), by fun_prop⟩ (fun _ => Real.exp_pos _)
  have hupper : (∫ x, Real.exp (-B x)) ≤ Real.exp (-b) := by
    calc
      _ ≤ ∫ _ : ι → SU2, Real.exp (-b) := by
        exact integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _
          (by fun_prop)) (integrable_const _)
          (fun x => Real.exp_le_exp.mpr (neg_le_neg (hB x)))
      _ = _ := by simp
  have ha := Real.log_le_log hlo hlower
  have hb := Real.log_le_log hposB hupper
  rw [Real.log_exp] at hb
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos (Real.exp_pos _) (pow_pos hL1 _)) _).ne',
    Real.log_exp, Real.log_pow, Real.log_div (Real.exp_pos _).ne' (pow_pos hL1 _).ne',
    Real.log_exp, Real.log_pow] at ha
  rw [Real.log_div hposB.ne' hposA.ne']
  linarith only [ha, hb]

/-- A source mean in the normalized cavity is bounded by the energy shift
and the entropy of the free Haar variables. -/
theorem haar_cavity_expectation_le_of_chord_bound {ι : Type*} [Fintype ι]
    (A F : C((ι → SU2), ℝ)) (q : ι → SU2) {a b L v : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x, A x ≤ a + L * ∑ i, ‖quaternion (x i) - quaternion (q i)‖)
    (hB : ∀ x, b ≤ A x - v * F x) :
    v * WilsonBlockElimination.expectation volume ⟨fun x => Real.exp (-A x), by fun_prop⟩ F ≤
      a - b + (Fintype.card ι : ℝ) * (5 / 2 + 16 * Real.log (1 + L)) := by
  let W : C((ι → SU2), ℝ) := ⟨fun x => Real.exp (-A x), by fun_prop⟩
  let G : C((ι → SU2), ℝ) := ⟨fun x => Real.exp (v * F x), by fun_prop⟩
  have hW (x : ι → SU2) : 0 < W x := Real.exp_pos _
  let μ := WilsonBlockElimination.normalizedLaw volume W
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume W hW
  have hi : Integrable (fun x => v * F x) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hG : Integrable (fun x => Real.exp (v * F x)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hi hG
  change Real.exp (∫ x, v * F x ∂μ) ≤ ∫ x, G x ∂μ at hj
  rw [integral_const_mul, WilsonBlockElimination.integral_normalizedLaw volume W hW F,
    WilsonBlockElimination.integral_normalizedLaw volume W hW G] at hj
  have he : WilsonBlockElimination.expectation volume W G =
      (∫ x, Real.exp (-(A x - v * F x))) / ∫ x, Real.exp (-A x) := by
    simp only [WilsonBlockElimination.expectation, W, G, ContinuousMap.coe_mk, ← Real.exp_add]
    simp_rw [neg_sub, sub_eq_add_neg, add_comm]
  rw [he] at hj
  have h := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at h
  exact h.trans (log_haar_partition_ratio_le_of_chord_bound A (A - v • F) q hL hA hB)

/-- A lower comparison for the literal perturbed cavity cost pays a linear
source force by completing the square. The displacement can be measured in
a rooted chart while the upper comparison uses product Haar chords. -/
theorem haar_cavity_expectation_le_of_quadratic_lower {ι : Type*} [Fintype ι]
    (A F : C((ι → SU2), ℝ)) (q : ι → SU2) (d : (ι → SU2) → ℝ)
    {L κ b B v : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (hA : ∀ x, A x ≤ A q + L * ∑ i, ‖quaternion (x i) - quaternion (q i)‖)
    (hB : ∀ x, A q + κ * d x ^ 2 - b * d x - B ≤ A x - v * F x) :
    v * WilsonBlockElimination.expectation volume ⟨fun x => Real.exp (-A x), by fun_prop⟩ F ≤
      B + b ^ 2 / (4 * κ) + (Fintype.card ι : ℝ) * (5 / 2 + 16 * Real.log (1 + L)) := by
  have hlower (x : ι → SU2) : A q - B - b ^ 2 / (4 * κ) ≤ A x - v * F x := by
    have hsq : b * d x - κ * d x ^ 2 ≤ b ^ 2 / (4 * κ) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * κ)).mpr
      nlinarith only [sq_nonneg (2 * κ * d x - b)]
    linarith only [hB x, hsq]
  have h := haar_cavity_expectation_le_of_chord_bound A F q hL hA hlower
  linarith only [h]

end HaarEntropy

section Conditional

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [Nonempty Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem compact_integrable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [IsFiniteMeasure m]
    (f : C(Z, ℝ)) : Integrable f m :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A local conditional estimate on the actual cavity is stable under
a tilt with bounded cavity oscillation. The common exterior multiplier
is arbitrary and the oscillation of the tilt across exteriors is free. -/
theorem weighted_cavity_mark_le (W R M : C(X × Y, ℝ)) (J : C(X, ℝ))
    (hW : ∀ p, 0 ≤ W p) (hM : ∀ p, 0 ≤ M p) (hJ : ∀ x, 0 ≤ J x)
    {δ b : ℝ} (hb : 0 ≤ b)
    (hosc : ∀ x y z, |R (x,y) - R (x,z)| ≤ δ)
    (hmark : ∀ x, (∫ y, W (x,y) * M (x,y) ∂ν) ≤ b * ∫ y, W (x,y) ∂ν) :
    (∫ p, J p.1 * (W p * Real.exp (R p) * M p) ∂(μ.prod ν)) ≤
      (Real.exp δ * b) * (∫ p, J p.1 * (W p * Real.exp (R p)) ∂(μ.prod ν)) := by
  let T : C(X × Y, ℝ) := W * ⟨Real.exp ∘ R, Real.continuous_exp.comp R.continuous⟩
  let j : C(X × Y, ℝ) := J.comp ⟨Prod.fst, continuous_fst⟩
  have hcomp (x : X) :
      (∫ y, T (x,y) * M (x,y) ∂ν) ≤ (Real.exp δ * b) * ∫ y, T (x,y) ∂ν := by
    let ex : C(Y, X × Y) := ⟨fun y ↦ (x,y), continuous_const.prodMk continuous_id⟩
    obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (R.comp ex).continuous.continuousOn
    let c := Real.exp (R (x,y₀))
    have hc : 0 ≤ c := Real.exp_nonneg _
    have hlo (y : Y) : c ≤ Real.exp (R (x,y)) :=
      Real.exp_le_exp.mpr (hy₀ (Set.mem_univ y))
    have hhi (y : Y) : Real.exp (R (x,y)) ≤ Real.exp δ * c := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hosc x y y₀)).2])
    have hW0 := compact_integrable ν (W.comp ex)
    have hT0 := compact_integrable ν (T.comp ex)
    have hM0 := compact_integrable ν ((W * M).comp ex)
    have hTM := compact_integrable ν ((T * M).comp ex)
    have h1 : (∫ y, T (x,y) * M (x,y) ∂ν) ≤ (Real.exp δ * c) * ∫ y, W (x,y) * M (x,y) ∂ν := by
      rw [← integral_const_mul]
      apply integral_mono hTM (hM0.const_mul _)
      intro y
      change W (x,y) * Real.exp (R (x,y)) * M (x,y) ≤ _
      calc
        _ ≤ W (x,y) * (Real.exp δ * c) * M (x,y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hhi y) (hW _)) (hM _)
        _ = _ := by
          change _ = Real.exp δ * c * (W (x,y) * M (x,y))
          ring
    have h2 : c * (∫ y, W (x,y) ∂ν) ≤ ∫ y, T (x,y) ∂ν := by
      rw [← integral_const_mul]
      apply integral_mono (hW0.const_mul _) hT0
      intro y
      change c * W (x,y) ≤ W (x,y) * Real.exp (R (x,y))
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hlo y) (hW _)
    calc
      _ ≤ (Real.exp δ * c) * (b * ∫ y, W (x,y) ∂ν) :=
        h1.trans (mul_le_mul_of_nonneg_left (hmark x) (by positivity))
      _ = (Real.exp δ * b) * (c * ∫ y, W (x,y) ∂ν) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  change (∫ p, (j * (T * M)) p ∂(μ.prod ν)) ≤
    (Real.exp δ * b) * (∫ p, (j * T) p ∂(μ.prod ν))
  have h1 := integral_prod (j * (T * M)) (compact_integrable (μ.prod ν) (j * (T * M)))
  have h2 := integral_prod (j * T) (compact_integrable (μ.prod ν) (j * T))
  rw [h1, h2, ← integral_const_mul]
  apply integral_mono
  · exact (compact_integrable (μ.prod ν) (j * (T * M))).integral_prod_left
  · exact ((compact_integrable (μ.prod ν) (j * T)).integral_prod_left).const_mul _
  intro x
  simp only [ContinuousMap.mul_apply, j, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    integral_const_mul]
  calc
    _ ≤ J x * ((Real.exp δ * b) * ∫ y, T (x,y) ∂ν) :=
      mul_le_mul_of_nonneg_left (hcomp x) (hJ x)
    _ = _ := by ring

end Conditional

open Mettapedia.ProbabilityTheory.CutoffAvoidance (cutoffIntegral)

/-- A localized marked estimate can discard the contacted factors in an
auxiliary law. If restoration holds there, arbitrary weakening of the
contacted factors in `[0,1]` is paid by the full restored partition. -/
theorem softened_mark_le_of_restoration {X L : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (g soft : L → C(X, ℝ)) (M : C(X, ℝ)) (hM : ∀ x, 0 ≤ M x)
    {F S T : Finset L} (hF : F ⊆ T \ S)
    (hg : ∀ l x, g l x ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ l x, soft l x ∈ Set.Icc (0 : ℝ) 1)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hrest : r ^ (T.card - F.card) * cutoffIntegral μ g 1 F ≤ cutoffIntegral μ g 1 T)
    (hmark : cutoffIntegral μ g M F ≤ ε * cutoffIntegral μ g 1 F) :
    r ^ (T.card - F.card) * (∫ x, M x *
        (∏ l ∈ T \ S, g l x) * (∏ l ∈ S, soft l x) ∂μ) ≤
      ε * cutoffIntegral μ g 1 T := by
  have hI : Integrable (fun x ↦ M x * (∏ l ∈ T \ S, g l x) *
      (∏ l ∈ S, soft l x)) μ :=
    ((M.continuous.mul (continuous_finsetProd _ fun l _ ↦ (g l).continuous)).mul
      (continuous_finsetProd _ fun l _ ↦ (soft l).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hIF : Integrable (fun x ↦ M x * ∏ l ∈ F, g l x) μ :=
    (M.continuous.mul (continuous_finsetProd _ fun l _ ↦ (g l).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdrop : (∫ x, M x * (∏ l ∈ T \ S, g l x) *
      (∏ l ∈ S, soft l x) ∂μ) ≤ cutoffIntegral μ g M F := by
    apply integral_mono hI hIF
    intro x
    calc
      _ ≤ M x * ∏ l ∈ T \ S, g l x :=
        mul_le_of_le_one_right (mul_nonneg (hM x) (prod_nonneg fun l _ ↦ (hg l x).1))
          (prod_le_one₀ (fun l _ ↦ (hs l x).1) fun l _ ↦ (hs l x).2)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (prod_le_prod_of_subset_of_le_one₀ hF (fun l _ ↦ (hg l x).1)
          (fun l _ _ ↦ (hg l x).2)) (hM x)
  calc
    _ ≤ r ^ (T.card - F.card) * (ε * cutoffIntegral μ g 1 F) :=
      mul_le_mul_of_nonneg_left (hdrop.trans hmark) (pow_nonneg hr _)
    _ = ε * (r ^ (T.card - F.card) * cutoffIntegral μ g 1 F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrest hε

open Mettapedia.Analysis.PolynomialCutoff

/-- The direct second response of the logarithmic cutoff, multiplied by
its own weight. The square of its first derivative loses two slack
powers, including when the log curvature has negative sign. -/
theorem weighted_cutoff_log_contact_le (x v a : ℝ) (hx : 0 < cutoff x) :
    |(iteratedDeriv 2 cutoff x - deriv cutoff x ^ 2 / cutoff x) * v ^ 2 +
        deriv cutoff x * a| ≤
      4000002000000 * cutoffSlack x ^ 3 * v ^ 2 +
        2000000 * cutoffSlack x ^ 4 * |a| := by
  let s := cutoffSlack x
  have hs := (cutoffSlack_bounds x).1
  have h₁ : |deriv cutoff x| ≤ 2000000 * s ^ 4 := by
    simpa [s, iteratedDeriv_one] using abs_iteratedDeriv_le_slack_pow 1 (by norm_num) x
  have h₂ : |iteratedDeriv 2 cutoff x| ≤ 2000000 * s ^ 3 := by
    simpa [s] using abs_iteratedDeriv_le_slack_pow 2 (by norm_num) x
  have hsq : deriv cutoff x ^ 2 ≤ 4000000000000 * s ^ 8 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hratio : deriv cutoff x ^ 2 / cutoff x ≤ 4000000000000 * s ^ 3 := by
    refine (div_le_iff₀ hx).2 (hsq.trans ?_)
    have h := mul_le_mul_of_nonneg_left (cutoff_slack_bounds x).1
      (show 0 ≤ 4000000000000 * s ^ 3 by positivity)
    dsimp only [s] at h ⊢
    nlinarith only [h]
  calc
    _ ≤ |(iteratedDeriv 2 cutoff x - deriv cutoff x ^ 2 / cutoff x) * v ^ 2| +
        |deriv cutoff x * a| := abs_add_le _ _
    _ ≤ ((2000000 + 4000000000000) * s ^ 3) * v ^ 2 + 2000000 * s ^ 4 * |a| := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg v)]
      have h := abs_sub (iteratedDeriv 2 cutoff x) (deriv cutoff x ^ 2 / cutoff x)
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hx.le)] at h
      have hsum := h.trans (add_le_add h₂ hratio)
      rw [← add_mul] at hsum
      exact add_le_add (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    _ = _ := by dsimp only [s]; ring

end Mettapedia.QuantumTheory.YangMills.WilsonErasureCutRestoration
