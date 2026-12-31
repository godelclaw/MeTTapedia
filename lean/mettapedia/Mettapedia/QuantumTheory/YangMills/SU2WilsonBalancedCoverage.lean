import Mettapedia.ProbabilityTheory.RandomSupport
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBalancedChain

/-!
# Nonlinear support estimates along the generated SU(2) chain

Carry a positive decomposition of the entire density. At each field
the relative weight of terms using every link of a prescribed set of
size m is at most C times the mth power of a scale parameter. Positivity
transports this inequality through the exact integral before counting
the possible seven-link subsets. The prefactor is paid once.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock (Field)
open WilsonLocalResponse (DependsOn)

variable {n : ℕ} {r C : ℝ}

def Covered (B : Finset (Link 4 n)) (r C : ℝ) (H : C(Field n, ℝ)) : Prop :=
  ∃ (I : Type) (P : Finset I) (D : I → Finset (Link 4 n)) (W : I → C(Field n, ℝ)),
    (∀ i ∈ P, 0 ≤ W i) ∧ (∀ i ∈ P, DependsOn (D i) (W i)) ∧
    (∑ i ∈ P, W i) = H ∧
    ∀ S ⊆ B, ∀ U, (∑ i ∈ P with S ⊆ D i, W i U) ≤ r^S.card * (C * H U)

/-- Only these fine links can contribute to the requested set. -/
def cone (B : Finset (Link 4 n)) : (j : ℕ) → Finset (Link 4 (scaleIndex n j))
  | 0 => B
  | j+1 => (cone B j).biUnion crossings

theorem cone_direction {B : Finset (Link 4 n)} {μ : Fin 4} (h : ∀ i ∈ B, i.2 = μ)
    (j : ℕ) : ∀ i ∈ cone B j, i.2 = μ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro i hi
    change i ∈ (cone B j).biUnion crossings at hi
    obtain ⟨e,he,h'⟩ := mem_biUnion.mp hi
    obtain ⟨x,_,hx⟩ := mem_image.mp h'
    exact (congrArg Prod.snd hx.symm).trans (ih e he)

theorem Covered.step {B : Finset (Link 4 n)} {H : C(Field (doubleIndex n), ℝ)}
    (h : Covered (B.biUnion crossings) r C H) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (K : Observation n) : Covered B (8*r^7) C (K.linear H) := by
  obtain ⟨I,P,D,W,hp,hd,hs,hm⟩ := h
  have hw (i) (hi : i ∈ P) : 0 ≤ K.linear (W i) := by
    simpa only [map_zero] using K.mono (hp i hi)
  have he : ∑ i ∈ P, K.linear (W i) = K.linear H := by rw [← map_sum,hs]
  refine ⟨I,P,fun i => active (D i),fun i => K.linear (W i),hw,
    fun i hi => K.depends_step (hd i hi),he,?_⟩
  intro T ht V
  have hn : 0 ≤ K.linear H V := by
    rw [← he,ContinuousMap.sum_apply]
    exact sum_nonneg fun i hi => hw i hi V
  have hd' : Set.PairwiseDisjoint (T : Set (Link 4 n)) crossings := fun _ _ _ _ h => crossings_disjoint h
  have ht' : ∀ i ∈ P, ∀ e ∈ active (D i), 7 ≤ (crossings e ∩ D i).card :=
    fun _ _ _ hi => (mem_filter.mp hi).2
  have hu (U : Finset (Link 4 (doubleIndex n))) (hs' : U ⊆ T.biUnion crossings) :
      ∑ i ∈ P with U ⊆ D i, K.linear (W i) V ≤ r ^ U.card * (C * K.linear H V) := by
    have hu' : U ⊆ B.biUnion crossings := hs'.trans (biUnion_subset_biUnion_of_subset_left crossings ht)
    have ha : (∑ i ∈ P with U ⊆ D i, W i) ≤ (r^U.card) • (C • H) := by
      intro A
      change (∑ i ∈ P with U ⊆ D i, W i) A ≤ r^U.card * (C * H A)
      rw [ContinuousMap.sum_apply]
      exact hm U hu' A
    have ha' := K.mono ha
    rw [map_sum,map_smul,map_smul] at ha'
    rw [← ContinuousMap.sum_apply]
    exact ha' V
  simpa only [show Nat.choose 8 7 = 8 by decide,Nat.cast_ofNat] using
    Mettapedia.ProbabilityTheory.RandomSupport.threshold
      (w := fun i => K.linear (W i) V) (fun i hi => hw i hi V) hr (mul_nonneg hc hn)
      hd' (fun e _ => crossings_card e) ht' hu

/-- Per-link parameter under repeated integration. -/
def rate (r : ℝ) : ℕ → ℝ
  | 0 => r
  | j+1 => rate (8*r^7) j

lemma rate_nonneg (hr : 0 ≤ r) (j : ℕ) : 0 ≤ rate r j := by
  induction j generalizing r with
  | zero => exact hr
  | succ j ih => exact ih (by positivity : 0 ≤ 8*r^7)

theorem rate_sq (r : ℝ) (j : ℕ) : 2 * rate r j ^ 2 = (2*r^2)^(7^j) := by
  induction j generalizing r with
  | zero => simp [rate]
  | succ j ih =>
    rw [rate,ih,pow_succ' (7 : ℕ) j,pow_mul]
    congr 1
    ring

theorem Covered.chain {B : Finset (Link 4 n)} {j : ℕ} {H : C(Field (scaleIndex n j), ℝ)}
    (h : Covered (cone B j) r C H) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (K : ∀ l, Observation l) : Covered B (rate r j) C (chain K n j H) := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih => exact ih (h.step hr hc (K _)) (by positivity)


variable {B E : Finset (Link 4 n)} {H F : C(Field n, ℝ)}

theorem Covered.nonneg (h : Covered B r C H) (U) : 0 ≤ H U := by
  obtain ⟨I,P,D,W,hp,_,rfl,_⟩ := h
  rw [ContinuousMap.sum_apply]
  exact sum_nonneg fun i hi => hp i hi U

/-- Only links inside the designated set count against the mark. -/
theorem Covered.mark (h : Covered B r 1 H) (hr : 0 < r) (hr' : r ≤ 1)
    (hF : DependsOn E F) (hf : 0 ≤ F) :
    Covered B r (r^(B ∩ E).card)⁻¹ (F * H) := by
  have hn := h.nonneg
  obtain ⟨I,P,D,W,hp,hd,hs,hm⟩ := h
  refine ⟨I,P,fun i => E ∪ D i,fun i => F * W i,
    fun i hi U => mul_nonneg (hf U) (hp i hi U),?_,?_,?_⟩
  · intro i hi U V h'
    have h₁ := hF U V (fun l hl => h' l (mem_union_left _ hl))
    have h₂ := hd i hi U V (fun l hl => h' l (mem_union_right _ hl))
    simp only [ContinuousMap.mul_apply,h₁,h₂]
  · rw [← mul_sum,hs]
  intro S hS U
  have hu : (P.filter fun i => S ⊆ E ∪ D i) = P.filter fun i => S \ E ⊆ D i := by
    ext i
    simp only [mem_filter,subset_iff,mem_union,mem_sdiff]
    grind
  have he := hm (S \ E) ((sdiff_subset).trans hS) U
  rw [hu]
  simp only [ContinuousMap.mul_apply,← mul_sum]
  have hx : S.card ≤ (S \ E).card + (B ∩ E).card := by
    have := card_sdiff_add_card_inter S E
    have hy := card_le_card (inter_subset_inter hS (Subset.refl E))
    omega
  have hy : r^(S \ E).card ≤ r^S.card * (r^(B ∩ E).card)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_of_le_one hr.le hr' hx
  calc
    _ ≤ F U * (r^(S \ E).card * (1 * H U)) := mul_le_mul_of_nonneg_left he (hf U)
    _ ≤ F U * ((r^S.card * (r^(B ∩ E).card)⁻¹) * (1 * H U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by simpa using hn U)) (hf U)
    _ = _ := by ring

/-- A relative estimate at arbitrary backgrounds differing in one slot. -/
theorem Covered.compare (h : Covered B r C H) {e : Link 4 n} (he : e ∈ B)
    {V W : Field n} (hVW : ∀ l, l ≠ e → V l = W l) :
    (1-r*C) * H V ≤ H W := by
  obtain ⟨I,P,D,Z,hp,hd,hs,hm⟩ := h
  have hb := hm {e} (singleton_subset_iff.mpr he) V
  simp only [card_singleton,pow_one,singleton_subset_iff] at hb
  have ha : H V - H W ≤ (∑ i ∈ P with e ∈ D i, Z i V) := by
    rw [← hs,ContinuousMap.sum_apply,ContinuousMap.sum_apply,← sum_sub_distrib,sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    · exact sub_le_self _ (hp i hi W)
    next hn =>
      have heq := hd i hi V W (fun l hl => hVW l (by rintro rfl; contradiction))
      exact sub_nonpos.mpr heq.le
  linarith only [ha,hb]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
