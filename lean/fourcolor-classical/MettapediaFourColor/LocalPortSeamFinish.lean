import MettapediaFourColor.LocalPortSeamShort
import MettapediaFourColor.LocalPortSeamOne

/-!
# Five cut requests finish the exceptional patterns

An exchange can pass through rows with more turns than the starting
minimum. Only the final result needs to supply petals or return to
the minimum with an excluded row.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {u v : Word 5}
variable {w : Word 10} {k : ℕ}

def Falls (k : ℕ) (w : Word 10) :=
  (∃ x, Petals (n := 5) w x) ∨
  (turns (n := 5) w).card ≤ k ∧ ¬ Locked (corners (n := 5) w) (hats (n := 5) w)

theorem Locked.out (b : Locked u v) (reach : Reaches (Falls k) w)
    (same : corners (n := 5) w = u ∧ hats (n := 5) w = v)
    (cost : k ≤ (turns (n := 5) w).card) : False := by
  cases b with
  | @ofField W _ H z p t no =>
    have eq : p ∘ z = w := by
      funext i
      obtain ⟨j,rfl|rfl⟩ := positions (n := 5) i
      · exact congrFun same.1.symm j
      exact congrFun same.2.symm j
    obtain ⟨q,e,⟨x,g⟩|⟨g,f⟩⟩ := reach t.disk p t.ok eq
    · exact no _ e x g
    rw [← eq] at cost
    exact f (follows t no e (g.trans cost))

private theorem paint {x : ℕ} (p : Petals (n := 5) w (band x)) : Reaches (Falls k) w :=
  stop (.inl ⟨_,p⟩)

private theorem markedLong (c : (turns (n := 5) w).card ≤ 2)
    (h : corners (n := 5) w = band 00001) (e : Mark (w (hat (0 : Fin 5)))) :
    Reaches (Falls 2) w := by
  apply stop
  refine .inr ⟨c,fun l => ?_⟩
  rw [h] at l
  exact (long_clear l).1 e

private theorem markedShort (c : (turns (n := 5) w).card ≤ 2)
    (h : corners (n := 5) w = band 00011)
    (e : Mark (w (hat (0 : Fin 5))) ∨ Mark (w (hat (3 : Fin 5)))) :
    Reaches (Falls 2) w := by
  apply stop
  refine .inr ⟨c,fun l => ?_⟩
  rw [h] at l
  exact e.elim (short_clear l).1 (short_clear l).2.2

private theorem many (c : (turns (n := 5) w).card ≤ 4)
    (h : renameLike (corners (n := 5) w) (band 00102) ∨
      renameLike (corners (n := 5) w) (band 00121)) : Reaches (Falls 4) w := by
  apply stop
  refine .inr ⟨c,fun l => ?_⟩
  rcases h with d|d
  · obtain ⟨_,g⟩ := l.rewriteRow d
    exact single_tie g (.inl rfl)
  obtain ⟨_,g⟩ := l.rewriteRow d
  exact single_tie g (.inr (.inl rfl))

theorem close_long : Reaches (Falls 2) (Crown.row 0101010212) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [Crown.row 0201010212,Crown.row 0202010212,Crown.row 0202020212,
      Crown.row 0131313212])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · apply markedLong <;> decide +kernel
  · apply markedLong <;> decide +kernel
  · apply markedLong <;> decide +kernel
  exact paint (x := 20203) (by unfold Petals; decide +kernel)

theorem close_four : Reaches (Falls 4) (Crown.row 0102120212) := by
  refine singleCut (a := ink 2) (i := 4)
    (choices := [Crown.row 0302320212,Crown.row 0102320212,Crown.row 0102102012])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> apply many <;> decide +kernel

private theorem last_step : Reaches (Falls 2) (Crown.row 0131301013) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [Crown.row 0231301013,Crown.row 0232301013,Crown.row 0232302013,
      Crown.row 0101031313])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact paint (x := 10232) (by unfold Petals; decide +kernel)
  · exact paint (x := 10232) (by unfold Petals; decide +kernel)
  · exact paint (x := 10132) (by unfold Petals; decide +kernel)
  apply markedShort <;> decide +kernel

private theorem middle_step : Reaches (Falls 2) (Crown.row 0121201013) := by
  refine singleCut (a := ink 1) (i := 4)
    (choices := [Crown.row 0131301013,Crown.row 0121301013,Crown.row 0121210103])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact last_step
  · exact paint (x := 30232) (by unfold Petals; decide +kernel)
  exact paint (x := 30321) (by unfold Petals; decide +kernel)

theorem close_short : Reaches (Falls 2) (Crown.row 0101021013) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [Crown.row 0301021013,Crown.row 0303021013,Crown.row 0121201013,
      Crown.row 0121201213])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · apply markedShort <;> decide +kernel
  · apply markedShort <;> decide +kernel
  · exact middle_step
  exact paint (x := 30302) (by unfold Petals; decide +kernel)

end
end FourColor.Augment.Local.Port.Dual.RingWalk
