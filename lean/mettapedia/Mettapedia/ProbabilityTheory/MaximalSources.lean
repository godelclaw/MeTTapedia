import Mathlib.MeasureTheory.Covering.Vitali
import Mettapedia.ProbabilityTheory.FiniteExponentialSources

/-!
# Exponential sources on maximal sets

A local exponential moment estimate on arbitrary prescribed subsets gives
a tail bound on simultaneous failures of many local averages, including
an extra exponential tilt on any deterministic set. The centers and
radii can be chosen from overlapping families. No independence of the
field is needed. A deterministic layer estimate also selects a dyadic
threshold whose square times the maximal volume is small compared with
the energy in a prescribed region.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.ProbabilityTheory.MaximalSources

variable {X ι Ω : Type*}
variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {f : X → Ω → ℝ} {a u v L : ℝ} {E : Set Ω}

/-- At every configuration of the event there is a disjoint witness
of total size at least L. It may depend on the entire configuration. -/
def Witnessed (b : ι → Finset X) (T : Finset ι) (f : X → Ω → ℝ)
    (L t : ℝ) (E : Set Ω) : Prop :=
  ∀ z ∈ E, ∃ s ⊆ T, (s : Set ι).PairwiseDisjoint b ∧
    L ≤ ((s.biUnion b).card : ℝ) ∧
    ∀ i ∈ s, t * (b i).card ≤ ∑ x ∈ b i, f x z

/-- A joint exponential tail bound with an additional source on B.
The entropy cost factors into one term per possible witness. -/
theorem source {b : ι → Finset X} {T : Finset ι} (B : Finset X)
    (hf : ∀ x z, 0 ≤ f x z) (hm : ∀ x, Measurable (f x))
    (hi : ∀ S : Finset X, Integrable (fun z ↦ exp (∑ x ∈ S, f x z)) μ)
    (he : ∀ S : Finset X, (∫ z, exp (∑ x ∈ S, f x z) ∂μ) ≤ exp (a * S.card))
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hE : MeasurableSet E)
    (hw : Witnessed b T f L (2 * (a + u + v)) E) :
    (∫ z in E, exp ((∑ x ∈ B, f x z) / 2) ∂μ) ≤
      exp (a * B.card - u * L) * ∏ i ∈ T, (1 + exp (-v * (b i).card)) := by
  let c (s : Finset ι) :=
    exp (-u * L - a * (s.biUnion b).card + ∑ i ∈ s, -v * (b i).card)
  let F (s : Finset ι) (z : Ω) :=
    c s * exp (∑ x ∈ B ∪ s.biUnion b, f x z)
  have hc (s : Finset ι) : 0 ≤ c s := (exp_pos _).le
  have hp (s : Finset ι) (z : Ω) : 0 ≤ F s z :=
    mul_nonneg (hc s) (exp_pos _).le
  have hit (s : Finset ι) : Integrable (F s) μ := (hi _).const_mul _
  have hB : Integrable (fun z ↦ exp ((∑ x ∈ B, f x z) / 2)) μ := by
    refine (hi B).mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact half_le_self (sum_nonneg fun x _ ↦ hf x z)
  have hpoint (z : Ω) (hz : z ∈ E) :
      exp ((∑ x ∈ B, f x z) / 2) ≤ ∑ s ∈ T.powerset, F s z := by
    obtain ⟨s, hs, hd, hl, ht⟩ := hw z hz
    refine le_trans ?_ (single_le_sum (f := fun s ↦ F s z)
      (fun s _ ↦ hp s z) (mem_powerset.mpr hs))
    have hsum : 2 * (a + u + v) * ((s.biUnion b).card : ℝ) ≤
        ∑ x ∈ s.biUnion b, f x z := by
      rw [card_biUnion hd, sum_biUnion hd, Nat.cast_sum, mul_sum]
      exact sum_le_sum ht
    have hleft := sum_le_sum_of_subset_of_nonneg
      (f := fun x ↦ f x z) (subset_union_left (s₁ := B) (s₂ := s.biUnion b))
      (fun x _ _ ↦ hf x z)
    have hright := sum_le_sum_of_subset_of_nonneg
      (f := fun x ↦ f x z) (subset_union_right (s₁ := B) (s₂ := s.biUnion b))
      (fun x _ _ ↦ hf x z)
    dsimp only [F, c]
    rw [← exp_add, exp_le_exp, ← mul_sum, ← Nat.cast_sum, ← card_biUnion hd]
    linarith only [hleft, hright, hsum, mul_le_mul_of_nonneg_left hl hu]

  have hi' := integrable_finsetSum T.powerset fun s _ ↦ hit s
  refine (setIntegral_mono_on hB.integrableOn hi'.integrableOn hE hpoint).trans ?_
  refine (setIntegral_le_integral hi' (Filter.Eventually.of_forall fun z ↦
    sum_nonneg fun s _ ↦ hp s z)).trans ?_
  rw [integral_finsetSum _ (fun s _ ↦ hit s), prod_one_add, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  dsimp only [F]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (he _) (hc s)).trans ?_
  dsimp only [c]
  rw [← exp_sum, ← exp_add, ← exp_add, exp_le_exp]
  have hc' : ((B ∪ s.biUnion b).card : ℝ) ≤ B.card + ((s.biUnion b).card : ℝ) := by
    exact_mod_cast card_union_le B (s.biUnion b)
  linarith only [mul_le_mul_of_nonneg_left hc' ha]

section Metric

variable [PseudoMetricSpace X] [Fintype X]

/-- A ball including its boundary, enumerated on the finite space. -/
def ball (x : X) (r : ℝ) : Finset X := univ.filter (fun y ↦ dist y x ≤ r)

@[simp] theorem mem_ball {x y : X} {r : ℝ} :
    y ∈ ball x r ↔ dist y x ≤ r := by simp [ball]

omit [MeasurableSpace Ω] in
/-- A doubling estimate controls the total size of disjoint witnesses.
The choice of radius need not be unique. -/
theorem witnesses {T : Finset ι} {x : ι → X} {r : ι → ℝ} {D t : ℝ}
    (J : Finset X) (hD : 0 < D)
    (hd : ∀ i ∈ T, ((ball (x i) (4 * r i)).card : ℝ) ≤ D * (ball (x i) (r i)).card)
    (hw : ∀ z ∈ E, ∀ y ∈ J, ∃ i ∈ T, y ∈ ball (x i) (r i) ∧
        t * (ball (x i) (r i)).card ≤ ∑ a ∈ ball (x i) (r i), f a z) :
    Witnessed (fun i ↦ ball (x i) (r i)) T f (J.card / D) t E := by
  intro z hz
  let b := fun i ↦ ball (x i) (r i)
  let A := T.filter (fun i ↦ t * (b i).card ≤ ∑ a ∈ b i, f a z)
  obtain ⟨R, hR⟩ := (A.finite_toSet.image r).bddAbove
  obtain ⟨S, hS, hdis, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (A : Set ι)
      x r R (fun i hi ↦ hR ⟨i, hi, rfl⟩) 4 (by norm_num)
  let s := (A.finite_toSet.subset hS).toFinset
  have hm (i : ι) : i ∈ s ↔ i ∈ S := Set.Finite.mem_toFinset _
  have hs : s ⊆ A := fun i hi ↦ hS ((hm i).mp hi)
  have hp : (s : Set ι).PairwiseDisjoint b := by
    intro i hi j hj hij
    change Disjoint (b i) (b j)
    rw [← disjoint_coe]
    have hb (i : ι) : ↑(b i) = Metric.closedBall (x i) (r i) := by
      ext k
      simp [b, Metric.mem_closedBall]
    rw [hb, hb]
    exact hdis ((hm i).mp hi) ((hm j).mp hj) hij
  have hsT := hs.trans (filter_subset _ _)
  refine ⟨s, hsT, hp, ?_, fun i hi ↦ (mem_filter.mp (hs hi)).2⟩
  let c := fun i ↦ ball (x i) (4 * r i)
  have hj : J ⊆ s.biUnion c := by
    intro y hy
    obtain ⟨i, hi, hiy, ht⟩ := hw z hz y hy
    obtain ⟨k, hk, hsub⟩ := hcov i (mem_filter.mpr ⟨hi, ht⟩)
    exact mem_biUnion.mpr ⟨k, (hm k).mpr hk, mem_ball.mpr
      (hsub (Metric.mem_closedBall.mpr (mem_ball.mp hiy)))⟩
  rw [div_le_iff₀ hD, mul_comm, card_biUnion hp, Nat.cast_sum, mul_sum]
  have hcard : (J.card : ℝ) ≤ ∑ i ∈ s, ((c i).card : ℝ) := by
    exact_mod_cast (card_le_card hj).trans card_biUnion_le
  exact hcard.trans (sum_le_sum fun i hi ↦ hd i (hsT hi))

/-- The probability price for testing a maximal average on every site
of J, with any additional tilt on B. The last sum in the exponent
accounts for all available scales. -/
theorem maximal {T : Finset ι} {x : ι → X} {r : ι → ℝ} {D : ℝ}
    (J B : Finset X) (hD : 0 < D)
    (hd : ∀ i ∈ T, ((ball (x i) (4 * r i)).card : ℝ) ≤ D * (ball (x i) (r i)).card)
    (hf : ∀ x z, 0 ≤ f x z) (hm : ∀ x, Measurable (f x))
    (hi : ∀ S : Finset X, Integrable (fun z ↦ exp (∑ x ∈ S, f x z)) μ)
    (he : ∀ S : Finset X, (∫ z, exp (∑ x ∈ S, f x z) ∂μ) ≤ exp (a * S.card))
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hE : MeasurableSet E)
    (hw : ∀ z ∈ E, ∀ y ∈ J, ∃ i ∈ T, y ∈ ball (x i) (r i) ∧
        2 * (a + u + v) * (ball (x i) (r i)).card ≤ ∑ w ∈ ball (x i) (r i), f w z) :
    (∫ z in E, exp ((∑ x ∈ B, f x z) / 2) ∂μ) ≤
      exp (a * B.card - u * (J.card / D) +
        ∑ i ∈ T, exp (-v * (ball (x i) (r i)).card)) := by
  refine (source B hf hm hi he ha hu hE (witnesses J hD hd hw)).trans ?_
  rw [exp_add, exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ ↦ by positivity)
    (fun i _ ↦ ?_)) (exp_pos _).le
  rw [add_comm]
  exact add_one_le_exp _

/-- The factor retained at a site after discarding values below half the threshold. -/
private def excess (t u : ℝ) : ℝ := if t ≤ 2 * u then 2 * u else 0

/-- All the layers together spend a bounded multiple of the energy at one site. -/
private lemma layers (n : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (∑ i ∈ range n, (t / 2 ^ i) * excess (t / 2 ^ i) u) ≤ min (4 * t * u) (8 * u ^ 2) := by
  induction n generalizing t with
  | zero => simp only [range_zero, sum_empty]; exact le_min (by positivity) (by positivity)
  | succ n ih =>
    rw [sum_range_succ', pow_zero, div_one]
    have he (i : ℕ) : t / 2 ^ (i + 1) = t / 2 / 2 ^ i := by
      rw [div_div, pow_succ, mul_comm (2 : ℝ)]
    simp_rw [he]
    have h := ih (t := t / 2) (by positivity)
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := h.trans (min_le_right _ _)
    unfold excess at *
    split_ifs with htu
    · have hsmall : 4 * t * u ≤ 8 * u ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right htu hu]
      refine le_trans ?_ (le_min le_rfl hsmall)
      linarith only [h₁]
    · rw [mul_zero, add_zero]
      exact le_min (by nlinarith only [h₁, mul_nonneg ht hu]) h₂

/-- The cost of the high sites in a fixed region controls the size of the
union of witnessed balls. Only the witnesses, and no enlarged balls, must
be contained in the region. -/
private theorem threshold {T : Finset ι} {x : ι → X} {r : ι → ℝ} {D t : ℝ}
    (G J : Finset X) {u : X → ℝ} (hu : ∀ a, 0 ≤ u a) (ht : 0 ≤ t) (hD : 0 < D)
    (hd : ∀ i ∈ T, ((ball (x i) (4 * r i)).card : ℝ) ≤ D * (ball (x i) (r i)).card)
    (hw : ∀ y ∈ J, ∃ i ∈ T, ball (x i) (r i) ⊆ G ∧ y ∈ ball (x i) (r i) ∧
        t * (ball (x i) (r i)).card ≤ ∑ a ∈ ball (x i) (r i), u a) :
    t ^ 2 * J.card ≤ D * ∑ a ∈ G, t * excess t (u a) := by
  let b := fun i ↦ ball (x i) (r i)
  let A := T.filter (fun i ↦ b i ⊆ G)
  have he (a : X) : 0 ≤ excess t (u a) := by
    unfold excess
    split <;> first | exact mul_nonneg (by norm_num) (hu _) | exact le_rfl
  have hw' (y) (hy : y ∈ J) : ∃ i ∈ A, y ∈ b i ∧
      t * (b i).card ≤ ∑ a ∈ b i, excess t (u a) := by
    obtain ⟨i, hi, hsub, hiy, hiu⟩ := hw y hy
    refine ⟨i, mem_filter.mpr ⟨hi, hsub⟩, hiy, ?_⟩
    have hc : ∑ a ∈ b i, 2 * u a ≤ ∑ a ∈ b i, (t + excess t (u a)) := by
      apply sum_le_sum
      intro a _
      unfold excess
      split <;> linarith
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hc
    change t * (b i).card ≤ ∑ a ∈ b i, u a at hiu
    linarith only [hc, hiu]
  obtain ⟨s, hs, hp, hl, hsum⟩ := witnesses
    (f := fun a (_ : Unit) ↦ excess t (u a)) (E := Set.univ) (t := t)
    (x := x) (r := r) (T := A) J hD
    (fun i hi ↦ hd i (mem_filter.mp hi).1) (fun _ _ ↦ hw') () trivial
  have hsub : s.biUnion b ⊆ G := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp (hs hi)).2 hai
  have htotal : t * (s.biUnion b).card ≤ ∑ a ∈ G, excess t (u a) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ he a))
    rw [card_biUnion hp, Nat.cast_sum, mul_sum, sum_biUnion hp]
    exact sum_le_sum hsum
  rw [← mul_sum]
  have hcard : (J.card : ℝ) ≤ (s.biUnion b).card * D := (div_le_iff₀ hD).mp hl
  calc
    _ ≤ t ^ 2 * ((s.biUnion b).card * D) := by gcongr
    _ = D * (t * (t * (s.biUnion b).card)) := by ring
    _ ≤ _ := by gcongr

/-- A deterministic energy bound for all dyadic maximal sets together.
The region G may be chosen after observing u. In particular it can be a
component of the union of balls at a lower threshold. -/
theorem dyadic_energy {T : Finset ι} {x : ι → X} {r : ι → ℝ} {D t : ℝ}
    (G : Finset X) (J : ℕ → Finset X) {u : X → ℝ} (n : ℕ)
    (hu : ∀ a, 0 ≤ u a) (ht : 0 ≤ t) (hD : 0 < D)
    (hd : ∀ i ∈ T, ((ball (x i) (4 * r i)).card : ℝ) ≤ D * (ball (x i) (r i)).card)
    (hw : ∀ k < n, ∀ y ∈ J k, ∃ i ∈ T, ball (x i) (r i) ⊆ G ∧ y ∈ ball (x i) (r i) ∧
        t / 2 ^ k * (ball (x i) (r i)).card ≤ ∑ a ∈ ball (x i) (r i), u a) :
    (∑ k ∈ range n, (t / 2 ^ k) ^ 2 * (J k).card) ≤
      8 * D * ∑ a ∈ G, u a ^ 2 := by
  refine (sum_le_sum (s := range n) fun k hk ↦
    threshold G (J k) hu (by positivity) hD hd (hw k (mem_range.mp hk))).trans ?_
  rw [← mul_sum, sum_comm, mul_comm 8 D, mul_assoc, mul_sum G _ 8]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦
    (layers n (hu a) ht).trans (min_le_right _ _)) hD.le

/-- Among n positive levels one pays at most 8D/n times the regional energy. -/
theorem select_threshold {T : Finset ι} {x : ι → X} {r : ι → ℝ} {D t : ℝ}
    (G : Finset X) (J : ℕ → Finset X) {u : X → ℝ} {n : ℕ} (hn : 0 < n)
    (hu : ∀ a, 0 ≤ u a) (ht : 0 < t) (hD : 0 < D)
    (hd : ∀ i ∈ T, ((ball (x i) (4 * r i)).card : ℝ) ≤ D * (ball (x i) (r i)).card)
    (hw : ∀ k < n, ∀ y ∈ J k, ∃ i ∈ T, ball (x i) (r i) ⊆ G ∧ y ∈ ball (x i) (r i) ∧
        t / 2 ^ k * (ball (x i) (r i)).card ≤ ∑ a ∈ ball (x i) (r i), u a) :
    ∃ k < n, (t / 2 ^ k) ^ 2 * (J k).card ≤ (8 * D / n) * ∑ a ∈ G, u a ^ 2 := by
  have h := dyadic_energy G J n hu ht.le hD hd hw
  by_contra! hbad
  have hlt := sum_lt_sum_of_nonempty (s := range n) (nonempty_range_iff.mpr hn.ne')
    (fun k hk ↦ hbad k (mem_range.mp hk))
  rw [sum_const, nsmul_eq_mul, card_range, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hlt
  exact (not_lt_of_ge h) hlt

end Metric

end Mettapedia.ProbabilityTheory.MaximalSources
