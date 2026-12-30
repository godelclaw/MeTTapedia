import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesEquality

/-!
# Positive zero sets of size at most two and clique covers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

theorem DNF.sub (h : DNF G B) (hs : X ⊆ B) : DNF G X := by
  obtain ⟨A,ha,hd⟩ := h
  exact ⟨_,ha,hd.mono_right hs⟩

theorem DNF.restrict (h : DNF G (B ∩ core G)) : DNF G B := by
  obtain ⟨A,ha,hd⟩ := h
  exact ⟨_,ha,disjoint_left.mpr fun _ hi hx =>
    disjoint_left.mp hd hi (mem_inter.mpr ⟨hx,in_core ha hi⟩)⟩

theorem DNF.left (h : DNF G {i,j}) : DNF G {i} :=
  h.sub (singleton_subset_iff.mpr (mem_insert_self ..))

theorem DNF.swap (h : DNF G {i,j}) : DNF G {j,i} := by rwa [pair_comm]

def Clique (G : Finset (Finset I)) (S : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, DNF G {i,j}

theorem DNF.clique (h : DNF G B) : Clique G B :=
  fun _ hi _ hj => h.sub (insert_subset hi (singleton_subset_iff.mpr hj))

def star (G : Finset (Finset I)) (S : Finset I) (i : I) :=
  if DNF G {i} then insert i (S.filter fun j => DNF G {i,j}) else S

theorem Clique.star (h : Clique G S) (i : I) : Clique G (TwoFamilies.star G S i) := by
  unfold TwoFamilies.star
  split_ifs with hh
  · intro j hj k hk
    rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hk with rfl|hk
    · simpa using hh
    · exact (mem_filter.mp hk).2
    · exact (mem_filter.mp hj).2.swap
    exact h _ (mem_filter.mp hj).1 _ (mem_filter.mp hk).1
  exact h

theorem DNF.star (h : DNF G {i,j}) (hj : j ∈ S ∨ i = j) :
    i ∈ TwoFamilies.star G S i ∧ j ∈ TwoFamilies.star G S i := by
  simp only [TwoFamilies.star,h.left,↓reduceIte]
  refine ⟨mem_insert_self ..,?_⟩
  rcases hj with hj|rfl
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hj,h⟩)
  exact mem_insert_self ..

structure Tiles (G : Finset (Finset I)) (A : Finset I) (H : Finset (Finset I)) : Prop where
  good : ∀ B ∈ H, Clique G B
  pair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → DNF G {i,j} → ∃ B ∈ H, i ∈ B ∧ j ∈ B

def extend (G H : Finset (Finset I)) (A S : Finset I) :=
  insert S (A.image (star G S) ∪ H)

theorem extend_size (G H : Finset (Finset I)) (A S : Finset I) :
    (extend G H A S).card ≤ H.card + A.card + 1 := by
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right ((card_union_le ..).trans (by
    rw [add_comm H.card]; exact Nat.add_le_add_right card_image_le _)) _

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
