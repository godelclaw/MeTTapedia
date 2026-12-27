import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mettapedia.Combinatorics.WitnessRigidity.SymmetricChainsLongest

/-!
# Maximum number of subsets covered by g chains

A rank r has at most one set on each chain. A single choice of chains
attains all these rank-by-rank upper bounds together.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
open Finset
open scoped Classical

variable {W I : Type*} {S : Finset W} {f : Finset W → I} {lo : I → ℕ}

variable {D : Finset (Finset W)} {g : ℕ}

/-- Assign one of g chains to each set. Only sets in D are constrained. -/
def Chains (D : Finset (Finset W)) (g : ℕ) :=
  ∃ a : Finset W → ℕ, (∀ x ∈ D, a x < g) ∧
    ∀ x ∈ D, ∀ y ∈ D, a x = a y → x.card ≤ y.card → x ⊆ y

def volume (m g : ℕ) : ℕ := ∑ r ∈ range (m+1), min g (m.choose r)

theorem by_size (sub : D ⊆ S.powerset) :
    D.card = ∑ r ∈ range (S.card+1), (D.filter fun x => x.card = r).card :=
  card_eq_sum_card_fiberwise (f := Finset.card) fun _ hx =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (card_le_card (mem_powerset.mp (sub hx))))

theorem Chains.upper (h : Chains D g) (sub : D ⊆ S.powerset) :
    D.card ≤ volume S.card g := by
  obtain ⟨a, ha, mono⟩ := h
  rw [by_size sub]
  apply sum_le_sum
  intro r _
  let E := D.filter fun x => x.card = r
  have inj : Set.InjOn a E := by
    intro x hx y hy eq
    obtain ⟨dx, cx⟩ := mem_filter.mp hx
    obtain ⟨dy, cy⟩ := mem_filter.mp hy
    exact eq_of_subset_of_card_le (mono x dx y dy eq (by omega)) (by omega)
  apply le_min
  · rw [← card_image_of_injOn inj, ← card_range g]
    apply card_le_card
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (ha x (mem_filter.mp hx).1)
  · rw [← card_powersetCard]
    apply card_le_card
    intro x hx
    obtain ⟨dx, cx⟩ := mem_filter.mp hx
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (sub dx), cx⟩

/-- Count a selected collection of chains and renumber its labels. -/
theorem Symmetric.select [Fintype I] (h : Symmetric S f lo) (g : ℕ) :
    ∃ D ⊆ S.powerset, Chains D g ∧ D.card = volume S.card g := by
  obtain ⟨T, _, size, low⟩ := cheapest univ lo (min_le_right g _)
  let D := S.powerset.filter fun x => f x ∈ T
  have sub : D ⊆ S.powerset := filter_subset _ _
  refine ⟨D, sub, ?_, ?_⟩
  · let code := Fintype.equivFin T
    refine ⟨fun x => if mem : f x ∈ T then (code ⟨f x,mem⟩).val else 0,
      fun x hx => ?_, fun x hx y hy eq le => ?_⟩
    · have mem := (mem_filter.mp hx).2
      simp only [dite_eq_left mem]
      exact lt_of_lt_of_le (Fin.isLt _) (by rw [Fintype.card_coe, size]; exact min_le_left _ _)
    · have ix := (mem_filter.mp hx).2
      have iy := (mem_filter.mp hy).2
      simp only [dite_eq_left ix, dite_eq_left iy] at eq
      exact h.chain (mem_powerset.mp (sub hx)) (mem_powerset.mp (sub hy))
        (congrArg Subtype.val (code.injective (Fin.ext eq))) le
  rw [by_size sub]
  apply sum_congr rfl
  intro r _
  have rank : S.card.choose r ≤ (univ : Finset I).card := by
    rw [← card_powersetCard, ← card_image_of_injOn (h.rank_inj r)]
    exact card_le_card (subset_univ _)
  have e : D.filter (fun x => x.card = r) = (powersetCard r S).filter (fun x => f x ∈ T) := by
    ext x
    simp [D, and_right_comm]
  rw [e, h.rank_card low, size, min_assoc, min_eq_right rank]

theorem maximum (S : Finset W) (g : ℕ) :
    ∃ D ⊆ S.powerset, Chains D g ∧ D.card = volume S.card g := by
  obtain ⟨I, inst, f, lo, h⟩ := decomposition S
  exact h.select g

end Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
