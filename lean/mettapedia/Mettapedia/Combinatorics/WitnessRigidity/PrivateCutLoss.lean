import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutOwner

/-!
# The loss of unique ownership is charged to parents already in use
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {s P : Finset ℕ} {u j r : ℕ} {i : Fin m}

def join (D : ℕ → Test X Y) (u : ℕ) (P : Finset ℕ) :=
  ∀ x y, ¬D u x y → ∃ j ∈ P, ¬D j x y

theorem expand (c : covers D s) (h : join D u P) :
    covers D (s.erase u ∪ P) := by
  intro x y
  obtain ⟨l,e,t⟩ := c x y
  by_cases a : l = u
  · obtain ⟨k,b,v⟩ := h x y (a ▸ t)
    exact ⟨k,mem_union_right _ b,v⟩
  exact ⟨l,mem_union_left _ (mem_erase.mpr ⟨a,e⟩),t⟩

theorem alone.promote (h : join D u P) (live : u ∈ s)
    (t : alone F D (s.erase u ∪ P) i j) (avoid : j ∉ s.erase u ∩ P) :
    i ∈ secure F D s := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases a : j ∈ P
  · have no : j ∉ s.erase u := fun g => avoid (mem_inter.mpr ⟨g,a⟩)
    refine ⟨u,live,?_⟩
    intro x y g l e f
    by_contra v
    have old := mem_erase.mpr ⟨v,e⟩
    exact no (t.2 x y g l (mem_union_left _ old) f ▸ old)
  have old := (mem_union.mp t.1).resolve_right a
  refine ⟨j,(mem_erase.mp old).2,?_⟩
  intro x y g l e f
  by_cases v : l = u
  · obtain ⟨k,b,w⟩ := h x y (v ▸ f)
    exact (a (t.2 x y g k (mem_union_right _ b) w ▸ b)).elim
  exact t.2 x y g l (mem_union_left _ (mem_erase.mpr ⟨v,e⟩)) f

theorem lost (h : join D u P) (live : u ∈ s) (c : covers D s)
    (a : narrow F D r) (early : ∀ j ∈ s, j < r) :
    #(secure F D (s.erase u ∪ P) \ secure F D s) ≤ #(s.erase u ∩ P) := by
  apply charge a (fun j e => early j (mem_erase.mp (mem_inter.mp e).1).2)
  intro i hi
  obtain ⟨b,n⟩ := mem_sdiff.mp hi
  obtain ⟨j,g⟩ := (mem_filter.mp b).2
  exact ⟨j,by_contra (fun e => n (g.promote h live e)),g.full_line (expand c h)⟩

theorem potential (h : join D u P) (live : u ∈ s) (c : covers D s)
    (a : narrow F D r) (early : ∀ j ∈ s, j < r) :
    #(s.erase u ∪ P) + #(secure F D (s.erase u ∪ P)) + 1 ≤
      #s + #(secure F D s) + #P := by
  have loss := lost h live c a early
  have b := card_union_add_card_inter (s.erase u) P
  have d := card_erase_add_one live
  have f := card_sdiff_add_card_inter (secure F D (s.erase u ∪ P)) (secure F D s)
  have m := card_le_card (inter_subset_right (s₁ := secure F D (s.erase u ∪ P))
    (s₂ := secure F D s))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
