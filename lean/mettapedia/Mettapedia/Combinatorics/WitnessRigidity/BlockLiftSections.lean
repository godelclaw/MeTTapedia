import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftLocal

/-!
# An unambiguous cover on each independent choice of live positions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {U V J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype J]

abbrev Sides (J U V : Type*) := J → U → V → Bool → Prop

def InBox (A : Sides J U V) (z : U → V) (j : J) (y : U → Bool) :=
  ∀ u, side (A j u) (z u) (y u)

/-- The only inputs tested have at most one absent position in each block. -/
structure Sections (F : (U → Bool) → Prop) (A : Sides J U V) : Prop where
  right : ∀ z y, F y ↔ ∃ j, InBox A z j y
  unique : ∀ z y i j, InBox A z i y → InBox A z j y → i = j

def Active (A : Sides J U V) (z : U → V) (j : J) :=
  ∀ u, ∃ d, side (A j u) (z u) d

noncomputable def cubes (A : Sides J U V) (z : U → V)
    (b : {j // Active A z j}) (u : U) := encode (side (A b.val u) (z u))

omit [Fintype U] [DecidableEq U] [Fintype V] [Fintype J] in
theorem shrunk (A : Sides J U V) (z : U → V)
    (b : {j // Active A z j}) (y : U → Bool) :
    fits (cubes A z b) y ↔ InBox A z b.val y :=
  forall_congr' fun u => decoded (b.property u) _

omit [Fintype U] [DecidableEq U] [Fintype V] [Fintype J] in
theorem intervals {F : (U → Bool) → Prop} {A : Sides J U V}
    (h : Sections F A) (z : U → V) : DisjointCover F (cubes A z) := by
  constructor
  · intro y
    rw [h.right z y]
    constructor
    · rintro ⟨j,hj⟩
      let b : {j // Active A z j} := ⟨j,fun u => ⟨y u,hj u⟩⟩
      exact ⟨b,(shrunk A z b y).mpr hj⟩
    rintro ⟨b,hb⟩
    exact ⟨b.val,(shrunk A z b y).mp hb⟩
  intro y i j a b
  exact Subtype.ext (h.unique z y _ _ ((shrunk _ _ _ _).mp a) ((shrunk _ _ _ _).mp b))

omit [DecidableEq U] in
theorem charge (A : Sides J U V) (z : U → V) :
    price (cubes A z) (Fintype.card V) =
      ∑ j, ∏ u, mass (Fintype.card V) (side (A j u) (z u)) := by
  let f := fun j => ∏ u, mass (Fintype.card V) (side (A j u) (z u))
  have g : ∑ j, f j = ∑ j : {j // Active A z j}, f j.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (Active A z) f]
    have zero (j : {j // ¬ Active A z j}) : f j.val = 0 := by
      have n := j.property
      unfold Active at n
      push Not at n
      obtain ⟨u,h⟩ := n
      exact prod_eq_zero (mem_univ u) (by simp [mass,h])
    simp [zero]
  rw [price,show (∑ j, ∏ u, mass (Fintype.card V) (side (A j u) (z u))) = _ from g]
  refine sum_congr rfl fun j _ => prod_congr rfl fun u _ => ?_
  simp only [mass,j.property u,ite_true,cubes]

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
