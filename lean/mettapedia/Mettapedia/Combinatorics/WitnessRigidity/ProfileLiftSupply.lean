import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftLocal

/-!
# From a single labelled base to blocks of arbitrarily large girth
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

universe u

open Filter

namespace Base

variable [DecidableEq A] {S : Base A} {p q : A → Colour → ℝ} {a B γ C : ℝ}
variable [Fintype A] [Nonempty A] {e : ℕ}

noncomputable def Local.block (h : Local S p q a B γ C)
    (edges : (∑ x, (S.ports x).card) = 2*e)
    [Fintype R] [Nonempty R] (T : Tree R (n+2)) :
    Block (Fintype.card A) e (Fintype.card R) n a B γ C where
  V := A × R
  fv := inferInstance
  ne := inferInstance
  G := S.lift T
  p := S.weight T p
  w := S.weight T q
  size := Fintype.card_prod _ _
  links := by rw [S.links,edges,mul_assoc]
  clear := S.clear T
  growth := h.growth T
  cost := h.contract T
  cap := h.cap T

theorem Local.supply (h : Local S p q a B γ C)
    (edges : (∑ x, (S.ports x).card) = 2*e) :
    Supply (Fintype.card A) e a B γ C := by
  intro n
  let R := Equiv.Perm (Truncation.Ball (n+2))
  refine ⟨Fintype.card R,Fintype.card_pos,?_⟩
  intro t ht
  have _ : NeZero t := ⟨ht.ne'⟩
  have got := h.block edges ((Truncation.tree (n+2)).copies t)
  rw [Fintype.card_prod,Fintype.card_fin] at got
  exact ⟨got⟩

theorem Local.separation (h : Local S p q a B γ C)
    (edges : (∑ x, (S.ports x).card) = 2*e)
    (ag : a < 3/2) (g : γ < 1) (cq : 0 ≤ C)
    {x : ℝ} (hx : 1 ≤ x) (lt : x^(2*Fintype.card A) < (3/2)^e) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
      Fintype.card G.B = n - n/2 ∧ Enough.{u} G (x^n) :=
  (h.supply edges).separation Fintype.card_pos h.pos ag h.decay g cq hx lt

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
