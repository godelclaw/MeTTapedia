import Mettapedia.Combinatorics.WitnessRigidity.SchurNinePlane

/-!
# The pair rank bound when two factors have the same column partition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Aligned.gap (h : Aligned A B) (a : Shape A o) (b : Shape B o)
    (ra : Rank A = 3) (rb : Rank B = 3) (no : ∀ s, ¬Nine A o s) :
    6 ≤ Rank (A*B) := by
  by_contra! low
  obtain ⟨t,ho,inj,big⟩ := a.transversal
  have g := h.general a b ra (by omega) no inj
  have plane : Plane A t :=
    ⟨g,le_antisymm ((dim_le _ _).trans ra.le) (g.lower (by omega) Subset.rfl)⟩
  have ib := h.inj inj
  have r : dim B t = 3 := by
    refine le_antisymm ((dim_le _ _).trans rb.le) ?_
    by_contra! small
    have le := b.line (s := t) (by omega)
    unfold directions at le
    rw [card_image_of_injOn ib] at le
    omega
  have cmp := plane.gap (n := 0) a.full b.full r (b.distance rb ib (by omega))
    big ho (a.spike.shrink (erase_subset_erase _ (subset_univ _)))
  exact low.not_ge (cmp.trans (dim_le _ _))

theorem Aligned.six (h : Aligned A B) (a : Shape A o) (b : Shape B o)
    (c : Shape C o) (d : Letter D o) (e : Letter E o)
    (ne : w o ≠ 0) (rel : Orth w univ (A*B) (C*(D*E))) (con : Connected (A*B)) :
    6 ≤ Rank (A*B) := by
  by_contra! small
  have g := growth a.full con
  have ar := a.rank
  have br := b.rank
  exact small.not_ge (h.gap a b (by omega) (by omega)
    (fun _ n => n.impossible h b c d e ne rel))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
