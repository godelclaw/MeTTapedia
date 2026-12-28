import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesCertificates

/-!
# Adaptive pointwise lower bounds on peak and total reads
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]

variable {E : (Finset V → R) → Finset V → Finset W → R}
  {D : Finset V → Finset W → Finset (Finset V)} {f : Finset V → R} {q : ℕ}

def Capacity (n h q : ℕ) : Prop := 1 ≤ q ∧ 2^n-1 ≤ (2^h-1)*q

omit [Fintype V] [DecidableEq W] in
theorem Certifies.row (hd : Certifies E f D) (h : Section E) (s : Finset V) :
    2^s.card ≤ ∑ t, (D s t).card := by
  rw [← card_powerset]
  exact (card_le_card (hd.cover h s)).trans card_biUnion_le

theorem Certifies.capacity (hd : Certifies E f D) (h : Section E)
    (bound : ∀ s t, (D s t).card ≤ q) :
    Capacity (Fintype.card V) (Fintype.card W) q := by
  refine ⟨(card_pos.mpr ⟨_,hd.diagonal h univ⟩).trans_le (bound _ _),?_⟩
  have hh := (card_le_card (hd.strict h univ)).trans card_biUnion_le
  have ht := hh.trans (sum_le_sum (fun t _ => bound univ t))
  simpa [card_erase_of_mem,Fintype.card_finset] using ht

omit [DecidableEq V] in
theorem total_rows (V : Type*) [Fintype V] :
    ∑ s : Finset V, 2^s.card = (3:ℕ)^Fintype.card V := by
  have hh := prod_one_add (f := fun _ : V => (2 : ℕ)) univ
  simpa using hh.symm

omit [DecidableEq W] in
theorem Certifies.total (hd : Certifies E f D) (h : Section E) :
    3^Fintype.card V ≤ ∑ s, ∑ t, (D s t).card := by
  rw [← total_rows]
  exact sum_le_sum fun s _ => hd.row h s

omit [DecidableEq W] in
theorem Certifies.equality (hd : Certifies E f D) (h : Section E)
    (ht : ∑ s, ∑ t, (D s t).card = 3^Fintype.card V) (s : Finset V) :
    ∑ t, (D s t).card = 2^s.card := by
  rw [← total_rows] at ht
  exact ((sum_eq_sum_iff_of_le (fun a (_ : a ∈ univ) => hd.row h a)).mp
    ht.symm s (mem_univ _)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
