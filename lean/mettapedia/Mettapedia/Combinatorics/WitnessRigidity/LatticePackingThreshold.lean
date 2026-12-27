import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingExact

/-!
# One extremal measure for all lower thresholds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {s t t' : Finset X} {d : X → Finset V} {b : V → M} {w w' : X → M}

theorem Packing.restrict (hp : Packing s d b t w) (P : X → Prop) :
    Packing (s.filter P) d b (t.filter P) w := by
  refine ⟨filter_subset_filter _ hp.inside,fun x hx => hp.nn x (mem_filter.mp hx).1,?_⟩
  intro v
  apply le_trans _ (hp.fits v)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset P _))
    (fun x hx _ => hp.nn x (mem_filter.mp hx).1)

theorem dominates [Lattice X] (hs : Closed s) (hd : Compatible d)
    (he : ∀ x ∈ s, (d x).Nonempty) (hb : ∀ v, 0 ≤ b v) :
    ∃ (t : Finset X) (w : X → M), Packing s d b t w ∧ Stair t d ∧
      ∀ (P : X → Prop), IdealTest P →
        ∀ t' w', Packing s d b t' w' →
          ∑ x ∈ t' with P x, w' x ≤ ∑ x ∈ t with P x, w x := by
  obtain ⟨t,w,hp,hst,h⟩ := simultaneous hs hd he b hb
  refine ⟨t,w,hp,hst,?_⟩
  intro P ht t' w' hp'
  obtain ⟨c,hc,heq⟩ := h P ht
  rw [heq]
  exact (hp'.restrict P).bound hc.hits

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem recover [PartialOrder X] (s : Finset X) (f g : X → M)
    (he : ∀ x ∈ s, ∑ y ∈ s with y ≤ x, f y = ∑ y ∈ s with y ≤ x, g y) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  suffices ∀ n : ℕ, ∀ z ∈ s, (s.filter (· ≤ z)).card = n → f z = g z from
    this _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hn
    have mem : z ∈ s.filter (· ≤ z) := mem_filter.mpr ⟨hz,le_rfl⟩
    have h := he z hz
    rw [← sum_erase_add _ _ mem,← sum_erase_add _ g mem] at h
    have prev : ∑ y ∈ (s.filter (· ≤ z)).erase z, f y =
        ∑ y ∈ (s.filter (· ≤ z)).erase z, g y := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨ys,yz⟩ := mem_filter.mp hy
      refine ih _ ?_ y ys rfl
      rw [← hn]
      apply card_lt_card
      exact ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans yz⟩,
        fun hh => ne (le_antisymm yz (mem_filter.mp (hh mem)).2)⟩
    rw [prev] at h
    exact add_left_cancel h

/-- Zero extension lets two supports use the same domain. -/
def atom (t : Finset X) (w : X → M) (x : X) := if x ∈ t then w x else 0

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem atom_sum (ht : t ⊆ s) (w : X → M) (P : X → Prop) :
    ∑ y ∈ s with P y, atom t w y = ∑ y ∈ t with P y, w y := by
  simp only [atom,← sum_filter,filter_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨ht h.1,h.2,h.1⟩⟩

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem unique_atoms [PartialOrder X]
    (he : ∀ x : X, ∑ y ∈ t with y ≤ x, w y = ∑ y ∈ t' with y ≤ x, w' y) :
    atom t w = atom t' w' := by
  funext x
  let r := insert x (t ∪ t')
  have ht : t ⊆ r := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have ht' : t' ⊆ r := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  apply recover r _ _ _ x (mem_insert_self _ _)
  intro z _
  rw [atom_sum ht,atom_sum ht',he]

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
