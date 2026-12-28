import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceFormula
import Mathlib.Combinatorics.Hall.Finite

/-!
# Allowed advice and heterogeneous error thresholds obey Hall inequalities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable [DecidableEq A] {allowed : I → Finset A} {δ : A → ℝ}

def Admissible (allowed : I → Finset A) (δ : A → ℝ) (menu : A → Response I) : Prop :=
  ∀ i, ∃ a ∈ allowed i, threshold I (δ a) ≤ score (menu a) i

def Hall (allowed : I → Finset A) (δ : A → ℝ) : Prop :=
  ∀ s : Finset I, s.card ≤ ∑ a ∈ s.biUnion allowed, capacity I (δ a)

theorem Admissible.hall {menu : A → Response I} (h : Admissible allowed δ menu) :
    Hall allowed δ := by
  intro s
  let L (a : A) := s.filter (fun i => threshold I (δ a) ≤ score (menu a) i)
  have he : s ⊆ (s.biUnion allowed).biUnion L := by
    intro i hi
    obtain ⟨a,ha,hh⟩ := h i
    exact mem_biUnion.mpr ⟨a,mem_biUnion.mpr ⟨i,hi,ha⟩,mem_filter.mpr ⟨hi,hh⟩⟩
  have hh (a) : Serves (δ a) (L a) (menu a) := fun i hi => (mem_filter.mp hi).2
  exact ((card_le_card he).trans card_biUnion_le).trans (sum_le_sum (fun a _ => (hh a).limit))

abbrev Slot (A : Type*) := Σ _ : A, ℕ

def slots (allowed : I → Finset A) (δ : A → ℝ) (i : I) : Finset (Slot A) :=
  (allowed i).sigma fun a => range (capacity I (δ a))

theorem slot_count (s : Finset I) :
    (s.biUnion (slots allowed δ)).card = ∑ a ∈ s.biUnion allowed, capacity I (δ a) := by
  have he : s.biUnion (slots allowed δ) =
      (s.biUnion allowed).sigma (fun a => range (capacity I (δ a))) := by
    ext x
    simp only [slots,mem_biUnion,mem_sigma]
    grind
  simp [he,card_sigma]

theorem Hall.assign (h : Hall allowed δ) :
    ∃ e : I → Slot A, Function.Injective e ∧ ∀ i, e i ∈ slots allowed δ i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  rw [slot_count]
  exact h s

theorem Hall.group (h : Hall allowed δ) :
    ∃ L : A → Finset I, Admissible allowed δ (fun a => maj (L a)) := by
  obtain ⟨e,he,hg⟩ := h.assign
  let L (a : A) := univ.filter (fun i => (e i).1 = a)
  have hh (a : A) : (L a).card ≤ capacity I (δ a) := by
    rw [← card_range (capacity I (δ a))]
    apply card_le_card_of_injOn (fun i => (e i).2)
    · intro i hi
      have ha := (mem_filter.mp hi).2
      rw [← ha]
      exact (mem_sigma.mp (hg i)).2
    intro i hi j hj hij
    apply he
    exact Sigma.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (heq_of_eq hij)
  refine ⟨L,fun i => ⟨(e i).1,(mem_sigma.mp (hg i)).1,?_⟩⟩
  exact fits.mp (hh _) i (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem hall_iff : (∃ menu : A → Response I, Admissible allowed δ menu) ↔ Hall allowed δ := by
  constructor
  · rintro ⟨_,h⟩
    exact h.hall
  intro h
  obtain ⟨_,hh⟩ := h.group
  exact ⟨_,hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
