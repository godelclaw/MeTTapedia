import Mettapedia.Combinatorics.WitnessRigidity.InterleavingMajority

/-!
# One local majority profile contains every finite nonempty powerset order
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
variable {n : ℕ}
def menu (s : Set (Fin n)) (h : s.Nonempty) : Tree (Fin 3) :=
  .choose (I := s) h.to_subtype (fun t => piece t.val)

theorem menu_score (s : Set (Fin n)) (h : s.Nonempty) (p : Fin 3 → Prop) :
    (menu s h).guarantees p ↔ majority p := by
  constructor
  · rintro ⟨i,hi⟩
    exact (score _ i.val).mp hi
  intro hp
  obtain ⟨i,hi⟩ := h
  exact ⟨⟨i,hi⟩,(score _ i).mpr hp⟩

theorem no_level (s : Set (Fin n)) (h : s.Nonempty) (i : ℕ) (a : Fin 3) :
    ¬level i a ≤ menu s h := by
  intro he
  have hp := accepts he ((one a a i).mpr rfl)
  obtain ⟨b,hb,hh⟩ := (menu_score s h _).mp hp a
  exact hb hh

theorem membership (s : Set (Fin n)) (h : s.Nonempty) (i : Fin n) :
    piece i ≤ menu s h ↔ i ∈ s := by
  constructor
  · intro ht
    unfold piece menu at ht
    rw [on_many] at ht
    obtain ⟨t,he⟩ := ht.resolve_left (not_or.mpr
      ⟨no_level s h _ _,no_level s h _ _⟩)
    exact (separate i t.val he).symm ▸ t.property
  intro hi
  exact (choose_le.mp (le_refl (menu s h))) ⟨i,hi⟩

theorem inclusion {s t : Set (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty) :
    menu s hs ≤ menu t ht ↔ s ⊆ t := by
  constructor
  · intro h i hi
    exact (membership t ht _).mp (((membership s hs _).mpr hi).trans h)
  intro h
  exact choose_le.mpr (fun i => (membership t ht i.val).mpr (h i.property))

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
