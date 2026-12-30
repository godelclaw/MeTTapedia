import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionDiagonal

/-!
# Independent composition retaining every local response bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} {T S : Finset I} {x y z : I} {i j : Four}
variable [Fintype I] {V : Four → Finset (Finset I)} {R : Table I}
variable {d : ℕ} {f g : I → I}
variable {w : Four → I → Bool}


def multiplicity (x y z : I) := if x = y ∨ x = z then 2 else 1

def withinGroup (f : I → I) (u : Four × I) := (u.1,f u.2)

theorem assembly_counts (R : Table I)
    (h : ∀ i, Regular (V i) d f g (w i)) (a b : Four × I) (hab : a ≠ b) :
    joint (assemble R V) a b =
      multiplicity b (withinGroup f a) (withinGroup g a) := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases hn : i = j
  · subst j
    have hh : x ≠ y := fun he => hab (he ▸ rfl)
    rw [same_group _ _ _ hh,((h i).localCounts x).counts y hh]
    simp [withinGroup,multiplicity]
  rw [different_groups R V hn]
  simp [withinGroup,multiplicity,Ne.symm hn]

theorem glue (R : Table I) (h : ∀ i, Regular (V i) d f g (w i)) :
    Regular (assemble R V) (d+Fintype.card I) (withinGroup f) (withinGroup g)
      (fun a => w a.1 a.2) := by
  have hh := assembly_size R fun i => (h i).rows
  have hn : Fintype.card (Four × I)+1 = 3*(d+Fintype.card I) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    have := (h 0).size
    omega
  refine ⟨hh,hn,(h 0).large.trans (Nat.le_add_right ..),?_⟩
  rintro ⟨i,x⟩
  have hx := (h i).localCounts x
  have hl : (i,x) ≠ withinGroup f (i,x) := fun he => hx.left (Prod.mk.inj he).2
  have hr : (i,x) ≠ withinGroup g (i,x) := fun he => hx.right (Prod.mk.inj he).2
  have hd : withinGroup f (i,x) ≠ withinGroup g (i,x) := fun he => hx.diff (Prod.mk.inj he).2
  have hc := assembly_counts R h (i,x)
  exact ⟨hl,hr,hd,diagonal hh hn hl hr hd hc,hc,
    (internal R V i hx.left hx.right).trans hx.overlap⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
