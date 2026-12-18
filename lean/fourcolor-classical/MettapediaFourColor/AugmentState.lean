import Mettapedia.GraphTheory.FourColor.ColorAlgebra
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Partial matchings and their sign fields

A legal state matches every pair of adjacent vertices of equal sign.
The remaining edges go between the two signs. No embedding or choice of
a completion enters the definitions.
-/
namespace FourColor
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type}

namespace Layer
variable (G : SimpleGraph V) (p : V → F2)

def horizontal : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p u = p v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

end Layer

namespace Augment

def Free (M : SimpleGraph V) (x : V) := ∀ y, ¬M.Adj x y

structure State (G M : SimpleGraph V) (q : V → F2) : Prop where
  sub : M ≤ G
  unique : ∀ ⦃x y z⦄, M.Adj x y → M.Adj x z → y = z
  signs : ∀ ⦃x y⦄, G.Adj x y → ¬M.Adj x y → q x ≠ q y

structure PairingChange (G N : SimpleGraph V) : Prop where
  sub : N ≤ G
  unique : ∀ ⦃x y z⦄, N.Adj x y → N.Adj x z → y = z

variable [Fintype V]

def rank (M : SimpleGraph V) := (Finset.univ.filter (Free M)).card

def loose (G : SimpleGraph V) (q : V → F2) :=
  Finset.univ.filter (Free (Layer.horizontal G q))

variable {M : SimpleGraph V}

theorem descent {N : SimpleGraph V} (keep : ∀ x, Free N x → Free M x)
    (gain : ∃ x, Free M x ∧ ¬Free N x) : rank N < rank M := by
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨keep, fun h => gain.elim fun x hx => hx.2 (h hx.1)⟩

structure Move (G M N : SimpleGraph V) : Prop extends PairingChange G N where
  keep : ∀ x, Free N x → Free M x
  gain : ∃ x, Free M x ∧ ¬Free N x

end Augment
end
end FourColor
