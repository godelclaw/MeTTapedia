import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingLift

/-!
# Paying the selected tests after a capacity change
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {s : Finset X} {d : X → Finset V} {c : Finset V} {u : V} {a : X}
variable {b : V → M} {δ : M}

/-- Remove the same mass at every resource used by the chosen outcome. -/
def debit (b : V → M) (r : Finset V) (δ : M) (v : V) :=
  b v - if v ∈ r then δ else 0

theorem debit_nn (hb : ∀ v, 0 ≤ b v) {r : Finset V} (h : ∀ v ∈ r, δ ≤ b v) :
    ∀ v, 0 ≤ debit b r δ v := by
  intro v
  apply sub_nonneg.mpr
  split
  · exact h v ‹_›
  · exact hb v

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem debit_eq (b : V → M) (r c : Finset V) (δ : M) :
    (∑ v ∈ c, debit b r δ v) + (∑ v ∈ c with v ∈ r, δ) = ∑ v ∈ c, b v := by
  simp only [debit,sum_sub_distrib,sum_filter,sub_add_cancel]

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem extend_price [Lattice X] (hs : Closed s) (hd : Compatible d)
    (has : a ∈ s) (ha : ∀ x ∈ s, a ≤ x) (hu : u ∈ d a)
    (hc : Irredundant (avoid s d u) d c) (b : V → M) :
    ∃ c' : Finset V, Irredundant s d c' ∧
      (∑ v ∈ c', b v) = b u + ∑ v ∈ c, debit b (d a) (b u) v := by
  by_cases h : ∃ v ∈ c, v ∈ d a
  · obtain ⟨v,hv,hva⟩ := h
    obtain ⟨hc',only⟩ := already_hit hs hd ha hu hc hv hva
    have single : c.filter (· ∈ d a) = {v} := by
      ext w
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => only w h.1 h.2,by rintro rfl; exact ⟨hv,hva⟩⟩
    refine ⟨c,hc',?_⟩
    rw [add_comm,← debit_eq b (d a) c (b u),single,sum_singleton]
  · have h : ∀ v ∈ c, v ∉ d a := fun v hv ha' => h ⟨v,hv,ha'⟩
    refine ⟨insert u c,add_hit has hu hc h,?_⟩
    rw [sum_insert hc.avoids]
    exact congrArg (b u + ·) (sum_congr rfl fun v hv => by simp [debit,h v hv])

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
