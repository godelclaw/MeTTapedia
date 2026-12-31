import Mettapedia.Combinatorics.VertexCoverSelection
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Simultaneous tails for inherited and new defects

A local two-input count squares the pattern parameter even when
the new marks are only conditionally controlled. The combinatorial
constant uses a weighted count of subsets of the required size.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Mettapedia.Combinatorics.VertexCoverSelection

namespace Mettapedia.ProbabilityTheory.CoverPatterns

variable {V X Ω : Type*} [DecidableEq V] [DecidableEq X]

omit [DecidableEq X] in
lemma card_pairs {R : Finset X} {m d : ℕ} (h : R.card ≤ d*m) {t : ℝ} (ht : 0 < t) :
    ((R.powersetCard (2*m)).card : ℝ) ≤ ((1+t)^d/t^2)^m := by
  let f (A : Finset X) := t ^ A.card
  have hh : ∑ A ∈ R.powersetCard (2*m), f A ≤ ∑ A ∈ R.powerset, f A := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg ht.le _)
    exact fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
  have he : ∑ A ∈ R.powerset, f A = (1+t)^R.card := by
    simpa [f] using (prod_one_add (f := fun _ => t) R).symm
  have hf : ∑ A ∈ R.powersetCard (2*m), f A =
      ((R.powersetCard (2*m)).card : ℝ) * t^(2*m) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ ha => congrArg (t^·) (mem_powersetCard.mp ha).2
  rw [hf,he] at hh
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,← pow_mul]
  exact hh.trans (pow_le_pow_right₀ (le_add_of_nonneg_right ht.le) h)

omit [DecidableEq X] in
lemma card_pairs_144 {R : Finset X} {m : ℕ} (h : R.card ≤ 144*m) :
    ((R.powersetCard (2*m)).card : ℝ) ≤ 40000^m :=
  (card_pairs h (by norm_num : (0:ℝ) < 1/72)).trans
    (pow_le_pow_left₀ (by positivity) (by norm_num) _)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p q : ℝ} {B : Ω → Finset X} {N J : Ω → Finset V}

omit [DecidableEq V] in
theorem inherited {T S : Finset V} {R : Finset X} (hr : R.card ≤ 144*T.card)
    (hs : ∀ ω, T ⊆ J ω → 2*T.card ≤ (R ∩ B ω).card)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ A : Finset X, μ.real {ω | A ⊆ B ω ∧ S ⊆ N ω} ≤ p^A.card * q^S.card) :
    μ.real {ω | T ⊆ J ω ∧ S ⊆ N ω} ≤ (40000 * p^2)^T.card * q^S.card := by
  let I := R.powersetCard (2*T.card)
  let f (A : Finset X) := {ω | A ⊆ B ω ∧ S ⊆ N ω}
  have he : {ω | T ⊆ J ω ∧ S ⊆ N ω} ⊆ ⋃ A ∈ I, f A := by
    intro ω hω
    obtain ⟨A,ha,ha'⟩ := exists_subset_card_eq (hs _ hω.1)
    exact Set.mem_iUnion₂.mpr ⟨A,mem_powersetCard.mpr ⟨ha.trans inter_subset_left,ha'⟩,
      ha.trans inter_subset_right,hω.2⟩
  apply (measureReal_mono he (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le I f).trans
  calc
    _ ≤ ∑ _A ∈ I, p^(2*T.card) * q^S.card := by
      refine sum_le_sum fun A ha => ?_
      rw [← (mem_powersetCard.mp ha).2]
      exact h A
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,← pow_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (card_pairs_144 hr) (by positivity)


/-- The extra set can depend on the input. It suffices to bound the
joint event of prescribed original and fresh marks. -/
theorem union_le (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ (A : Finset X) (S : Finset V), μ.real {ω | A ⊆ B ω ∧ S ⊆ N ω} ≤ p^A.card * q^S.card)
    (hs : ∀ T : Finset V, ∃ R : Finset X, R.card ≤ 144*T.card ∧
        ∀ ω, T ⊆ J ω → 2*T.card ≤ (R ∩ B ω).card)
    (T : Finset V) :
    μ.real {ω | T ⊆ J ω ∪ N ω} ≤ (40000 * p^2 + q)^T.card := by
  let f (S : Finset V) := {ω | S ⊆ J ω ∧ T \ S ⊆ N ω}
  have he : {ω | T ⊆ J ω ∪ N ω} ⊆ ⋃ S ∈ T.powerset, f S := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨T ∩ J ω,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hω ht)).resolve_left fun hj => hn (mem_inter.mpr ⟨ht,hj⟩)
  apply (measureReal_mono he (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le T.powerset f).trans
  rw [← prod_const, prod_add (fun _ => 40000 * p^2) (fun _ => q)]
  refine sum_le_sum fun S _ => ?_
  obtain ⟨R,hr,hu⟩ := hs S
  rw [prod_const,prod_const]
  exact inherited μ hr hu hp hq (fun A => h A (T \ S))

/-- At most sixteen original slots per cell, with at most nine cells
in a closed neighbourhood. The cover is chosen from the random input. -/
theorem select_le [Fintype V] {G : SimpleGraph V} {b : V → Bool}
    (hb : ∀ x y, G.Adj x y → b x ≠ b y)
    (cell : V → Finset X) (hd : ∀ x y, x ≠ y → Disjoint (cell x) (cell y))
    (hc : ∀ x, (cell x).card ≤ 16)
    (hood : V → Finset V) (hn : ∀ x, (hood x).card ≤ 9)
    (he : ∀ x, x ∈ hood x) (ha : ∀ x y, G.Adj x y → y ∈ hood x)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ (A : Finset X) (S : Finset V), μ.real {ω | A ⊆ B ω ∧ S ⊆ N ω} ≤ p^A.card * q^S.card)
    (T : Finset V) :
    μ.real {ω | T ⊆ select G cell (B ω) ∪ N ω} ≤ (40000 * p^2 + q)^T.card := by
  apply union_le μ hp hq h _ T
  intro S
  refine ⟨(S.biUnion hood).biUnion cell,?_,?_⟩
  · have h₁ := card_biUnion_le_card_mul S hood 9 (fun x _ => hn x)
    have h₂ := card_biUnion_le_card_mul (S.biUnion hood) cell 16 (fun x _ => hc x)
    omega
  · intro ω hs
    exact supply G cell (B ω) hb hd hs
      (fun x hx => mem_biUnion.mpr ⟨x,hx,he x⟩)
      (fun x hx y hy => mem_biUnion.mpr ⟨x,hx,ha x y hy⟩)

end Mettapedia.ProbabilityTheory.CoverPatterns
