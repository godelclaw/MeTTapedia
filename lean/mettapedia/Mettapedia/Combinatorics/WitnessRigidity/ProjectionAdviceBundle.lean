import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceHall

/-!
# Several fixed predictors with advice at each length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable [DecidableEq A] {allowed : I → Finset A} {δ : A → ℝ}

def Hits (allowed : I → Finset A) (δ : A → ℝ) (menu : A → Response I) (i : I) :=
  ∃ a ∈ allowed i, threshold I (δ a) ≤ score (menu a) i

def Supply (allowed : I → Finset A) (δ : A → ℝ) (k : ℕ) :=
  ∀ s : Finset I, s.card ≤ k * ∑ a ∈ s.biUnion allowed, capacity I (δ a)

def copies (allowed : I → Finset A) (k : ℕ) (i : I) :=
  (univ : Finset (Fin k)) ×ˢ allowed i

theorem supply_iff {k : ℕ} : Supply allowed δ k ↔
    Hall (copies allowed k) (fun p => δ p.2) := by
  have he (s : Finset I) : s.biUnion (copies allowed k) =
      (univ : Finset (Fin k)) ×ˢ s.biUnion allowed := by
    ext x
    simp [copies]
  simp only [Supply,Hall,he,sum_product,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem bundle_iff {k : ℕ} :
    (∃ m : Fin k → A → Response I, ∀ i, ∃ j, Hits allowed δ (m j) i) ↔
      Supply allowed δ k := by
  rw [supply_iff,← hall_iff]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨fun p => m p.1 p.2,fun i => ?_⟩
    obtain ⟨j,a,ha,hh⟩ := hm i
    exact ⟨(j,a),mem_product.mpr ⟨mem_univ _,ha⟩,hh⟩
  rintro ⟨m,hm⟩
  refine ⟨fun j a => m (j,a),fun i => ?_⟩
  obtain ⟨⟨j,a⟩,ha,hh⟩ := hm i
  exact ⟨j,a,(mem_product.mp ha).2,hh⟩

theorem unrestricted [Fintype A] {k : ℕ} {d : ℝ} :
    Supply (fun _ : I => (univ : Finset A)) (fun _ => d) k ↔
      Fintype.card I ≤ k * (Fintype.card A * capacity I d) := by
  have he (s : Finset I) (hs : s.Nonempty) :
      s.biUnion (fun _ => (univ : Finset A)) = univ := by
    obtain ⟨i,hi⟩ := hs
    exact eq_univ_of_forall (fun a => mem_biUnion.mpr ⟨i,hi,mem_univ _⟩)
  constructor
  · intro h
    rcases isEmpty_or_nonempty I with hi|hi
    · simp
    simpa [he univ univ_nonempty] using h univ
  intro h s
  by_cases hs : s.Nonempty
  · rw [he _ hs,sum_const,card_univ,smul_eq_mul]
    exact (card_le_univ s).trans h
  simp [not_nonempty_iff_eq_empty.mp hs]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
