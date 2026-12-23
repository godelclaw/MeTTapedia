import Mettapedia.Combinatorics.PolymerGas.CoverInteraction

/-!
# The regular logarithm in a gas with exceptional labels

For a fixed family of exceptional objects the regular partition is
restricted by their combined footprint. Expand its logarithm by subsets
of the regular labels. Each connected subset supplies a single optional
factor, even when it represents infinitely many repeated terms of a
power series. This gives a finite exact change of activities.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {X R : Type*} [Fintype R] [DecidableEq R] (supp : R → Finset X) (w : R → ℝ)

/-- The regular gas outside an obstacle. -/
def regularPartition (B : Finset X) : ℝ :=
  partitionFunction (plaquetteGraph supp) w (univ.filter fun p => Disjoint (supp p) B)

/-- Exact coefficient of the logarithm on one support of labels. -/
def regularLog : Finset R → ℝ :=
  coefficient (activatedLogPartition (plaquetteGraph supp) w univ)

/-- Avoiding an additional footprint deletes exactly the logarithmic terms
that meet it. -/
theorem sum_regularLog (hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) w L)
    (B : Finset X) :
    ∑ S ∈ connectedPlaquettes supp with Disjoint (plaquetteSupport supp S) B,
      regularLog supp w S = Real.log (regularPartition supp w B) := by
  let L := univ.filter fun p => Disjoint (supp p) B
  have he (S : Finset R) :
      Disjoint (plaquetteSupport supp S) B ↔ S ⊆ L := by
    rw [plaquetteSupport, disjoint_biUnion_left]
    exact ⟨fun h p hp => mem_filter.mpr ⟨mem_univ _, h p hp⟩,
      fun h p hp => (mem_filter.mp (h hp)).2⟩
  have hz : (∑ S ∈ L.powerset, regularLog supp w S) =
      Real.log (regularPartition supp w B) := by
    simpa only [zeta, regularLog, activatedLogPartition, univ_inter, regularPartition, L]
      using zeta_coefficient (activatedLogPartition (plaquetteGraph supp) w univ) L
  rw [← hz]
  apply sum_subset
  · intro S h
    exact mem_powerset.mpr ((he S).mp (mem_filter.mp h).2)
  · intro S hS hs
    apply coefficient_activatedLogPartition_eq_zero_of_not_connected _ _ hpos
    exact fun hc => hs (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩,
      (he S).mpr (mem_powerset.mp hS)⟩)

def logCorrection (S : Finset R) : ℝ := Real.exp (-regularLog supp w S) - 1

/-- All orders on one set of regular labels are summed before the product
is expanded. The normalization is the full regular partition outside B. -/
theorem regularPartition_union (hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) w L)
    (B E : Finset X) :
    regularPartition supp w (B ∪ E) = regularPartition supp w B *
      ∏ S ∈ connectedPlaquettes supp with
        Disjoint (plaquetteSupport supp S) B ∧ ¬Disjoint (plaquetteSupport supp S) E,
        (1 + logCorrection supp w S) := by
  have he : Real.log (regularPartition supp w (B ∪ E)) =
      Real.log (regularPartition supp w B) +
      ∑ S ∈ connectedPlaquettes supp with
        Disjoint (plaquetteSupport supp S) B ∧ ¬Disjoint (plaquetteSupport supp S) E,
        -regularLog supp w S := by
    rw [← sum_regularLog supp w hpos, ← sum_regularLog supp w hpos]
    simp_rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : Disjoint (plaquetteSupport supp S) B
    · by_cases h' : Disjoint (plaquetteSupport supp S) E <;>
        simp [disjoint_union_right, h, h']
    · simp [disjoint_union_right, h]
  have h : ∀ D, 0 < regularPartition supp w D := fun _ => hpos _
  rw [← Real.exp_log (h (B ∪ E)), he, Real.exp_add, Real.exp_log (h B), Real.exp_sum]
  exact congrArg (_ * ·) (prod_congr rfl (fun S _ => by unfold logCorrection; ring))

/-- The site bound includes the activity itself in the exclusion sum. -/
theorem koteckyPreissCondition_of_hits {a : R → ℝ} {δ : ℝ} (z : R → ℂ)
    (hne : ∀ i, (supp i).Nonempty) (hδ : 0 ≤ δ)
    (hit : ∀ x, ∑ i : R with x ∈ supp i, ‖z i‖ * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    KoteckyPreissCondition (plaquetteGraph supp) z a := by
  refine ⟨fun i => (mul_nonneg (Nat.cast_nonneg _) hδ).trans (hsize i), ?_⟩
  intro i S hS
  have hn : i ∉ S := fun hi => (hS i hi).1 rfl
  rw [← sum_insert (f := fun u => ‖z u‖ * Real.exp (a u)) hn]
  apply (sum_le_of_hits _ (supp i) (fun j x => x ∈ supp j)
    (fun j _ => mul_nonneg (norm_nonneg (z j)) (Real.exp_pos (a j)).le) ?_).trans
  · apply le_trans (b := ∑ _x ∈ supp i, δ)
    · apply sum_le_sum
      intro x _
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun j _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) (hit x)
    · simpa only [sum_const, nsmul_eq_mul] using hsize i
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · obtain ⟨x, hx⟩ := hne j
      exact ⟨x, hx, hx⟩
    · exact not_disjoint_iff.mp (hS j hj).2

/-- Per-site criterion for removing a regular gas. Costs on unions can
include arbitrary submultiplicative spatial weights. The logarithm has
the same budget as the incoming, exponentially weighted activities. -/
theorem regularLog_hit (W : UnionWeight R) {a : R → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hδ : 0 ≤ δ)
    (hit : ∀ x, ∑ i : R with x ∈ supp i, W {i} * |w i| * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    (∀ L, 0 < partitionFunction (plaquetteGraph supp) w L) ∧
    ∀ x, ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      W S * |regularLog supp w S| ≤ δ := by
  let ρ := fun i => W {i} * |w i|
  have hρ (i) : 0 ≤ ρ i := mul_nonneg (zero_le_one.trans (W.one_le _)) (abs_nonneg _)
  let z := fun i => ((-ρ i : ℝ) : ℂ)
  have hz (i) : ‖z i‖ = ρ i := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ i)]
  have hD := dobrushinCondition_of_koteckyPreiss (koteckyPreissCondition_of_hits supp z hne hδ
    (by simpa only [hz] using (show ∀ x, ∑ i : R with x ∈ supp i,
      ρ i * Real.exp (a i) ≤ δ from hit)) hsize)
  refine ⟨partitionFunction_pos_of_dobrushin (hD.mono_activity ?_), ?_⟩
  · intro i
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (W.one_le _)
  · intro x
    have hn (S) : 0 ≤ W S * |regularLog supp w S| :=
      mul_nonneg (zero_le_one.trans (W.one_le _)) (abs_nonneg _)
    apply (sum_le_of_hits _ (univ.filter (fun i => x ∈ supp i)) (fun S i => i ∈ S)
      (fun S _ => hn S) ?_).trans
    · apply le_trans _ (hit x)
      apply sum_le_sum
      intro i _
      have hh := sum_weighted_log_coefficients_le (plaquetteGraph supp) W hρ hD
        (a := w) (fun _ => le_rfl) univ i
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2⟩)
        (fun S _ _ => hn S)) (hh.trans ?_)
      rw [hz]
      have h := mul_nonneg (hρ i) (Real.exp_pos (a i)).le
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos
        (show 0 < 1 + ρ i * Real.exp (a i) by linarith)
    · intro S hS
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (mem_filter.mp hS).2
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, hi⟩

/-- The extra activities needed for the cover also have a small
weighted sum per site. -/
theorem logCorrection_hit (W : UnionWeight R) {δ : ℝ} (hδ : δ ≤ 1) (x : X)
    (hit : ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      W S * |regularLog supp w S| ≤ δ) :
    ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      W S * |logCorrection supp w S| ≤ 2 * δ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hit (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  have hs : |-regularLog supp w S| ≤ 1 := by
    rw [abs_neg]
    apply (le_mul_of_one_le_left (abs_nonneg _) (W.one_le S)).trans
    exact (single_le_sum (f := fun T => W T * |regularLog supp w T|)
      (fun _ _ => mul_nonneg (zero_le_one.trans (W.one_le _)) (abs_nonneg _)) hS).trans
        (hit.trans hδ)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (W.one_le _))
  simpa only [abs_neg, logCorrection] using Real.abs_exp_sub_one_le hs

namespace CoverGas

variable {C A : Type*} (G : CoverGas A X C)

/-- Mixed label type. Only connected sets of regular labels are used. -/
abbrev Mixed := ↥G.pool ⊕ ↥(connectedPlaquettes supp)

/-- Adjoin the interactions which remove the part of the regular
logarithm meeting a primary configuration. -/
def withRegular : CoverGas A X (Mixed supp G) where
  pool := univ.image Sum.inl
  tags := Sum.elim (fun i => G.tags i.1) (fun _ => ∅)
  foot := Sum.elim (fun i => G.foot i.1) (fun S => plaquetteSupport supp S.1)
  weight := Sum.elim (fun i => G.weight i.1) (fun S => logCorrection supp w S.1)
  occupied := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact G.occupied _ i.2

private theorem optional_iff (I : Finset (Mixed supp G)) (B : Finset X)
    (S : ↥(connectedPlaquettes supp)) :
    Sum.inr S ∈ (withRegular supp w G).interactions I B ↔
      Disjoint (plaquetteSupport supp S.1) B ∧
      ¬Disjoint (plaquetteSupport supp S.1) (I.biUnion (withRegular supp w G).foot) := by
  rw [mem_interactions]
  simp only [withRegular, Sum.elim_inr, mem_image, Sum.inl_ne_inr, and_false,
    exists_false, not_false_eq_true, true_and]

private theorem mixed_nonempty (hne : ∀ i, (supp i).Nonempty)
    (hg : ∀ i ∈ G.pool, (G.foot i).Nonempty) (v : Mixed supp G) :
    ((withRegular supp w G).foot v).Nonempty := by
  cases v with
  | inl i => exact hg _ i.2
  | inr S =>
    obtain ⟨p⟩ := (mem_filter.mp S.2).2.nonempty
    obtain ⟨x, hx⟩ := hne p.1
    exact ⟨x, mem_biUnion.mpr ⟨p.1, p.2, hx⟩⟩

private theorem mixed_prod (I : Finset (Mixed supp G)) (B : Finset X) :
    (∏ v ∈ (withRegular supp w G).interactions I B, (1 + (withRegular supp w G).weight v)) =
    ∏ S ∈ connectedPlaquettes supp with Disjoint (plaquetteSupport supp S) B ∧
      ¬Disjoint (plaquetteSupport supp S) (I.biUnion (withRegular supp w G).foot),
      (1 + logCorrection supp w S) := by
  symm
  apply prod_bij (fun S h => Sum.inr ⟨S, (mem_filter.mp h).1⟩)
  · intro S h
    exact (optional_iff supp w G I B _).mpr (mem_filter.mp h).2
  · intro S _ T _ h
    exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro (i|S) h
    · exact (((mem_interactions _).mp h).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).elim
    · exact ⟨S.1, mem_filter.mpr ⟨S.2, (optional_iff supp w G I B S).mp h⟩, rfl⟩
  · exact fun _ _ => rfl

theorem regular_dressing [Fintype X] (hne : ∀ i, (supp i).Nonempty)
    (hg : ∀ i ∈ G.pool, (G.foot i).Nonempty)
    (hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) w L)
    (S : Finset A) (B : Finset X) (F : Finset (Mixed supp G) → ℝ) :
    let H := withRegular supp w G
    regularPartition supp w B * (∑ Γ ∈ H.dress.covers S B,
      F (H.primary (Γ.biUnion id)) * ∏ U ∈ Γ, H.dress.weight U) =
    ∑ I ∈ H.covers S B, F I * (∏ i ∈ I, H.weight i) *
      regularPartition supp w (B ∪ I.biUnion H.foot) := by
  dsimp only
  rw [sum_dressed _ (mixed_nonempty supp w G hne hg), mul_sum]
  apply sum_congr rfl
  intro I _
  rw [regularPartition_union supp w hpos, mixed_prod]
  ring

private theorem disjoint_image_iff {V K Y : Type*} [DecidableEq V] {e : K → V}
    (he : Function.Injective e) (f : V → Finset Y) (I : Finset K) :
    (I.image e : Set V).PairwiseDisjoint f ↔ (I : Set K).PairwiseDisjoint (fun i => f (e i)) := by
  constructor
  · intro h i hi j hj hij
    exact h (mem_image_of_mem e hi) (mem_image_of_mem e hj) (he.ne hij)
  · intro h v hv u hu hvu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact h hi hj (fun h => hvu (congrArg e h))

private theorem sum_pool_image {V K : Type*} [Fintype K] [DecidableEq V]
    (H : CoverGas A X V) (e : K → V) (he : Function.Injective e)
    (hp : univ.image e = H.pool) (S : Finset A) (B : Finset X)
    (F : Finset V → ℝ) :
    ∑ I ∈ H.covers S B, F I =
    ∑ I ∈ univ.filter (fun I : Finset K =>
      I.biUnion (fun i => H.tags (e i)) = S ∧
      Disjoint (I.biUnion (fun i => H.foot (e i))) B ∧
      (I : Set K).PairwiseDisjoint (fun i => H.tags (e i)) ∧
      (I : Set K).PairwiseDisjoint (fun i => H.foot (e i))), F (I.image e) := by
  symm
  have hh (I : Finset K) : I.image e ⊆ H.pool := by
    rw [← hp]
    exact image_mono e (subset_univ _)
  apply sum_bij (fun I _ => I.image e)
  · intro I hI
    rw [mem_covers, image_biUnion, image_biUnion, disjoint_image_iff he, disjoint_image_iff he]
    exact ⟨hh I, (mem_filter.mp hI).2⟩
  · exact fun _ _ _ _ h => image_injective he h
  · intro J hJ
    have hs := (H.mem_covers.mp hJ).1
    rw [← hp] at hs
    obtain ⟨I, -, rfl⟩ := subset_image_iff.mp hs
    rw [mem_covers, image_biUnion, image_biUnion, disjoint_image_iff he, disjoint_image_iff he] at hJ
    exact ⟨I, mem_filter.mpr ⟨mem_univ _, hJ.2⟩, rfl⟩
  · exact fun _ _ => rfl

/-- Recover precisely the original primary labels, including their
internal choices, from a collection of mixed objects. -/
def original (I : Finset (Mixed supp G)) : Finset C :=
  I.biUnion (Sum.elim (fun i => {i.1}) (fun _ => ∅))

/-- The signed restricted sum is a full regular partition times a new
cover gas. This also transports any function of the selected primary
objects. All three sums have their original normalization. -/
theorem sum_with_regular [Fintype X] (hne : ∀ i, (supp i).Nonempty)
    (hg : ∀ i ∈ G.pool, (G.foot i).Nonempty)
    (hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) w L)
    (S : Finset A) (B : Finset X) (F : Finset C → ℝ) :
    let H := withRegular supp w G
    regularPartition supp w B * (∑ Γ ∈ H.dress.covers S B,
      F (original supp G (H.primary (Γ.biUnion id))) * ∏ U ∈ Γ, H.dress.weight U) =
    ∑ I ∈ G.covers S B, F I * (∏ i ∈ I, G.weight i) *
      regularPartition supp w (B ∪ I.biUnion G.foot) := by
  dsimp only
  have he : Function.Injective (Sum.inl : ↥G.pool → Mixed supp G) := Sum.inl_injective
  have hv : Function.Injective (Subtype.val : ↥G.pool → C) := Subtype.val_injective
  have hp : univ.image (Subtype.val : ↥G.pool → C) = G.pool := by
    ext i
    simp
  rw [regular_dressing supp w G hne hg hpos S B (fun I => F (original supp G I)),
    sum_pool_image (withRegular supp w G) _ he rfl, sum_pool_image G _ hv hp]
  apply sum_congr rfl
  intro I _
  have horig : original supp G (I.image Sum.inl) = I.image Subtype.val := by
    unfold original
    rw [image_biUnion]
    ext i
    simp
  rw [horig, prod_image he.injOn, prod_image hv.injOn, image_biUnion, image_biUnion]
  rfl

end CoverGas

/-- All configurations dominated by the same input activities have a
single summable envelope, even when the configuration is chosen separately
for every output cluster. -/
theorem regularLog_envelope (W : UnionWeight R) {a ρ : R → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hit : ∀ x, ∑ i : R with x ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    (∀ x, ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      W S * |regularLog supp (-ρ) S| ≤ δ) ∧
    ∀ w : R → ℝ, (∀ i, |w i| ≤ ρ i) →
      (∀ L, 0 < partitionFunction (plaquetteGraph supp) w L) ∧
      (∀ S, |regularLog supp w S| ≤ |regularLog supp (-ρ) S|) ∧
      ∀ S ∈ connectedPlaquettes supp, |logCorrection supp w S| ≤
        2 * |regularLog supp (-ρ) S| := by
  have hh := (regularLog_hit supp (-ρ) W hne hδ (a := a)
    (by simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg (hρ _)] using hit) hsize).2
  let z := fun i => ((-ρ i : ℝ) : ℂ)
  have hz (i) : ‖z i‖ = ρ i := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ i)]
  have hD := dobrushinCondition_of_koteckyPreiss (koteckyPreissCondition_of_hits supp z hne hδ (a := a)
    (fun x => le_trans (sum_le_sum (fun i _ => by
      rw [hz]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (hρ i) (W.one_le _)) (Real.exp_pos _).le)) (hit x)) hsize)
  refine ⟨hh, ?_⟩
  intro u hu
  refine ⟨partitionFunction_pos_of_dobrushin (hD.mono_activity ?_), ?_⟩
  · intro i
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
    exact hu i
  · have hm (S) : |regularLog supp u S| ≤ |regularLog supp (-ρ) S| := by
      have h := activatedLogPartition_majorizes (plaquetteGraph supp)
        (supportCardinalityWeight supp 0 le_rfl) hρ hD (a := u)
        (fun i => by simpa using hu i) univ S
      simp only [supportCardinalityWeight_apply, zero_mul, Real.exp_zero, one_mul,
        negativeActivatedLogPartition, coefficient_neg, Pi.neg_apply] at h
      exact h.trans (neg_le_abs _)
    refine ⟨hm, ?_⟩
    intro S hS
    obtain ⟨p⟩ := (mem_filter.mp hS).2.nonempty
    obtain ⟨x, hx⟩ := hne p.1
    have hs : |-regularLog supp u S| ≤ 1 := by
      rw [abs_neg]
      apply (hm S).trans
      apply (le_mul_of_one_le_left (abs_nonneg _) (W.one_le S)).trans
      apply le_trans _ ((hh x).trans hδ')
      apply single_le_sum (f := fun T => W T * |regularLog supp (-ρ) T|)
      · exact fun _ _ => mul_nonneg (zero_le_one.trans (W.one_le _)) (abs_nonneg _)
      · exact mem_filter.mpr ⟨hS, mem_biUnion.mpr ⟨p.1, p.2, hx⟩⟩
    have hu := Real.abs_exp_sub_one_le hs
    rw [abs_neg] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (hm S) (by norm_num))

end Mettapedia.Combinatorics.PolymerGas
