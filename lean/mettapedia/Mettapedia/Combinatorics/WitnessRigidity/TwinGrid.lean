import Mettapedia.Combinatorics.WitnessRigidity.TernaryLift

/-!
# Two covers of a finite set with at most one point per intersection
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [Fintype X] [Fintype Z] {R S : Z → X → Prop}

structure Grid (R S : Z → X → Prop) where
  cell : Z × Z ≃ X
  row : ∀ a b, R a (cell (a,b))
  col : ∀ a b, S b (cell (a,b))
  unique : ∀ a b x, R a x → S b x → cell (a,b) = x

theorem grid (r : ∀ x, ∃ z, R z x) (s : ∀ x, ∃ z, S z x)
    (one : ∀ a b x y, R a x → S b x → R a y → S b y → x = y)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X) :
    Nonempty (Grid R S) := by
  choose v e using r
  choose w f using s
  let code (x : X) := (v x,w x)
  have inj : Function.Injective code := by
    intro x y g
    obtain ⟨i,j⟩ := Prod.mk.inj g
    exact one (v x) (w x) x y (e x) (f x) (i.symm ▸ e y) (j.symm ▸ f y)
  have eq := (Fintype.card_le_of_injective code inj).antisymm (by rwa [Fintype.card_prod])
  let cell := (Equiv.ofBijective code
    ((Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,eq⟩)).symm
  have inv (a b) : code (cell (a,b)) = (a,b) := cell.symm_apply_apply _
  have row (a b) : R a (cell (a,b)) := by
    have g := e (cell (a,b))
    rw [(Prod.mk.inj (inv a b)).1] at g
    exact g
  have col (a b) : S b (cell (a,b)) := by
    have g := f (cell (a,b))
    rw [(Prod.mk.inj (inv a b)).2] at g
    exact g
  exact ⟨cell,row,col,fun a b x => one a b _ x (row a b) (col a b)⟩

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
