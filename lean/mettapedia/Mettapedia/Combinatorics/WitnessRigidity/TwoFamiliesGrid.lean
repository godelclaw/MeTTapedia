import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMatching

/-!
# The exact maximum number of short minimal transversals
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

def row (a : ℕ) (i : Fin b) : Finset (Fin b × Fin a) :=
  univ.image fun j => (i,j)

def grid (a b : ℕ) : Finset (Finset (Fin b × Fin a)) :=
  univ.image (row a)

theorem row_size {E : Finset (Fin b × Fin a)} (he : E ∈ grid a b) : E.card = a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [row,card_image_of_injective _ (fun j k h => congrArg Prod.snd h)]
  simp

theorem grid_matching (a b : ℕ) :
    (grid a b : Set (Finset (Fin b × Fin a))).Pairwise Disjoint := by
  intro X hx Y hy hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  apply disjoint_left.mpr
  intro p hs ht
  obtain ⟨x,_,he⟩ := mem_image.mp hs
  obtain ⟨y,_,he'⟩ := mem_image.mp ht
  have h : i = j := congrArg Prod.fst (he.trans he'.symm)
  exact (hn (congrArg (row a) h)).elim

theorem grid_card (hp : 0 < a) (b : ℕ) : (grid a b).card = b := by
  have hi : Function.Injective (row (b := b) a) := by
    intro i j h
    let x : Fin a := ⟨0,hp⟩
    have hh : (i,x) ∈ row a j := h ▸ mem_image_of_mem _ (mem_univ x)
    obtain ⟨y,_,he⟩ := mem_image.mp hh
    exact congrArg Prod.fst he.symm
  rw [grid,card_image_of_injective _ hi]
  simp

theorem grid_size (hp : 0 < a) (b : ℕ) : (blocker (grid a b)).card = a^b := by
  rw [matching_card (grid_matching a b) (a := a) (fun _ => row_size),grid_card hp]

theorem grid_width (hp : 0 < a) {T : Finset (Fin b × Fin a)} (ht : T ∈ blocker (grid a b)) :
    T.card = b := (matching_width (grid_matching a b) ht).trans (grid_card hp _)

theorem minimal_optimal (hp : 0 < a) (b : ℕ) :
    IsGreatest {m | ∃ (I : Type) (G H : Finset (Finset I)),
      (∀ E ∈ G, E.card ≤ a) ∧ (∀ T ∈ H, Minimal G T) ∧
        (∀ T ∈ H, T.card ≤ b) ∧ H.card = m} (a^b) := by
  constructor
  · exact ⟨_,grid a b,blocker (grid a b),fun _ h => (row_size h).le,
      fun _ => mem_blocker.mp,fun _ h => (grid_width hp h).le,grid_size hp b⟩
  rintro _ ⟨_,_,_,ha,hm,hb,rfl⟩
  exact minimal_count hp ha hm hb

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
