import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountFilter

/-!
# The unique subset coefficients for detecting divisibility
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def small (s : Finset W) (q : ℕ) := s.powerset.filter fun t => t.card < q

theorem mem_small {s t : Finset W} : t ∈ small s q ↔ t ⊆ s ∧ t.card < q := by
  simp only [small,mem_filter,mem_powerset]

theorem by_size (s : Finset W) (p q : ℕ) :
    ∑ t ∈ small s q, (-1 : ZMod p)^t.card = sieve p q s.card := by
  have hh : ∀ t ∈ small s q, t.card ∈ range q :=
    fun t ht => mem_range.mpr (mem_small.mp ht).2
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro i hi
  have he : (small s q).filter (fun t => t.card = i) = powersetCard i s := by
    ext t
    rw [mem_filter,mem_small,mem_powersetCard]
    have := mem_range.mp hi
    grind
  rw [he]
  have h : ∀ t ∈ powersetCard i s, (-1 : ZMod p)^t.card = (-1)^i :=
    fun _ ht => by rw [(mem_powersetCard.mp ht).2]
  rw [sum_congr rfl h,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

def coeff (p q : ℕ) (t : Finset W) : ZMod p := if t.card < q then (-1)^t.card else 0

def Reads (s : Finset W) (q : ℕ) (c : Finset W → ZMod p) :=
  ∀ t ⊆ s, ∑ u ∈ t.powerset, c u = if q ∣ t.card then 1 else 0

theorem reads (hp : p.Prime) (s : Finset W) (r : ℕ) : Reads s (p^r) (coeff p (p^r)) := by
  intro t _
  rw [← sieve_eq hp,← by_size,small,sum_filter]
  rfl

theorem unique {s t : Finset W} {c f : Finset W → ZMod p}
    (hc : Reads s q c) (hf : Reads s q f) (ht : t ⊆ s) : c t = f t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have he := (hc t ht).trans (hf t ht).symm
    have hh : t ∈ t.powerset := mem_powerset.mpr (Subset.refl _)
    have h₁ : ∑ u ∈ t.powerset.erase t, c u = ∑ u ∈ t.powerset.erase t, f u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨hne,hu⟩ := mem_erase.mp hu
      have hs := mem_powerset.mp hu
      exact ih u (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩) (hs.trans ht)
    rw [← sum_erase_add _ c hh,← sum_erase_add _ f hh,h₁] at he
    exact add_left_cancel he

theorem degree {s : Finset W} {c : Finset W → ZMod p}
    (hp : p.Prime) (h : Reads s (p^r) c) (t : Finset W) (ht : t ⊆ s) :
    c t ≠ 0 ↔ t.card < p^r := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have := ZMod.nontrivial p
  rw [unique h (reads hp s _) ht,coeff]
  split <;> rename_i hh
  · have h₁ : IsUnit (-1 : ZMod p) := isUnit_one.neg
    exact iff_of_true (h₁.pow _).ne_zero hh
  exact iff_of_false (not_not.mpr rfl) hh

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
