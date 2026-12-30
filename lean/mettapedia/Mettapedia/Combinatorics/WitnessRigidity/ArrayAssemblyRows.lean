import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyLayer

/-!
# One distinct slope per core group removes all cross-group parallel collisions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}


def coords (H : Schedule G J b r l) (g : G) := univ.filter fun j => g ∈ H.outer j

structure Data (H : Schedule G J b r l) (n s m w : ℕ) [NeZero s] where
  label : Fin n → ZMod s
  even : ∀ h, (univ.filter fun i => label i = h).card ≤ w
  word : ∀ g, Fin n → ↥(coords H g) → Piece s b m
  balanced : ∀ g, Balanced (word g)

variable (D : Data H n s m w)

def Data.coreRow (j : J) (x : Pt s) :=
  layer (H.core j) fun g =>
    univ.filter fun i => D.label i = height (slopes H j g) x

def Data.outerRow (j : J) (x : Pt s) :=
  layer (H.outer j) fun g => univ.filter fun i =>
    x ∈ (D.word g.val i ⟨j,mem_filter.mpr ⟨mem_univ _,g.property⟩⟩).val

def Data.row (j : J) (x : Pt s) := D.coreRow j x ∪ D.outerRow j x

theorem Data.core_cap (j : J) (x : Pt s) : (D.coreRow j x).card ≤ b*w := by
  have hh := layer_cap (H.core j) (fun g =>
    univ.filter fun i => D.label i = height (slopes H j g) x)
    (v := 1) (w := w) (fun _ => by rw [one_mul]; exact D.even _)
  rwa [one_mul,H.width] at hh

theorem Data.outer_cap (j : J) (x : Pt s) :
    s^2*(D.outerRow j x).card ≤ r*((n+s^2)*m) := by
  unfold outerRow
  conv => rhs; rw [← H.depth j]
  refine layer_cap _ _ fun g => ?_
  have hh := D.balanced g.val ⟨j,mem_filter.mpr ⟨mem_univ _,g.property⟩⟩ x
  rw [Fintype.card_fin] at hh
  exact (Nat.mul_le_mul_left _ different_decisions).trans hh

def Capacity (b r n s m w u : ℕ) :=
  s^2*(b*w) + r*((n+s^2)*m) ≤ s^2*u

theorem Data.row_cap (hc : Capacity b r n s m w u) (j : J) (x : Pt s) :
    (D.row j x).card ≤ u := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s^2 by exact pow_pos (NeZero.pos s) 2)
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  rw [mul_add]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (D.core_cap j x)) (D.outer_cap j x)).trans hc

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
