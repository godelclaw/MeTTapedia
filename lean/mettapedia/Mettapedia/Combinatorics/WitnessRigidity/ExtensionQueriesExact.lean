import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesBound

/-!
# The easiest table and a universal list schedule have the same frontier
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]
variable {q k : ℕ}

def Possible (V W R : Type*) [Fintype V] [Fintype W] [CommRing R] (q k : ℕ) :=
  ∃ (E : (Finset V → R) → Finset V → Finset W → R) (f : Finset V → R)
    (D : Finset V → Finset W → Finset (Finset V)),
    Section E ∧ Certifies E f D ∧ (∀ s t, (D s t).card ≤ q) ∧
      ∑ s, ∑ t, (D s t).card ≤ k

def Universal (V W R : Type*) [Fintype V] [Fintype W] [CommRing R] (q k : ℕ) :=
  ∃ (E : (Finset V → R) → Finset V → Finset W → R)
    (D : Finset V → Finset W → Finset (Finset V)),
    Section E ∧ (∀ f, Certifies E f D) ∧ (∀ s t, (D s t).card ≤ q) ∧
      ∑ s, ∑ t, (D s t).card ≤ k

omit [Nontrivial R] [DecidableEq V] [DecidableEq W] [CharP R 2] in
theorem Universal.possible (h : Universal V W R q k) : Possible V W R q k := by
  obtain ⟨E,D,he,hd,hq,hk⟩ := h
  exact ⟨E,0,D,he,hd 0,hq,hk⟩

theorem Possible.necessary (h : Possible V W R q k) :
    Capacity (Fintype.card V) (Fintype.card W) q ∧ 3^Fintype.card V ≤ k := by
  obtain ⟨E,f,D,he,hd,hq,hk⟩ := h
  exact ⟨hd.capacity he hq,(hd.total he).trans hk⟩

omit [Nontrivial R] in
theorem sufficient (h : Capacity (Fintype.card V) (Fintype.card W) q)
    (ht : 3^Fintype.card V ≤ k) : Universal V W R q k := by
  obtain ⟨c,hc⟩ := codes h
  exact ⟨_,_,section_of_labels (colors c),valid _,bounded c hc h.1,(total_exact _).trans_le ht⟩

theorem exact_budget : Universal V W R q k ↔
    Capacity (Fintype.card V) (Fintype.card W) q ∧ 3^Fintype.card V ≤ k :=
  ⟨fun h => h.possible.necessary, fun h => sufficient h.1 h.2⟩

theorem no_adaptive_gain : Possible V W R q k ↔ Universal V W R q k :=
  ⟨fun h => exact_budget.mpr h.necessary, Universal.possible⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
