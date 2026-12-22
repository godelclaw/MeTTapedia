import MettapediaFourColor.LocalLadderStart

/-! # Propagation from equal signs on one cap

Equality on two consecutive posts forces their tie to take the opposite
sign. A whole row of equal signs forces every rung into the matching,
so the next row is forced to have the opposite sign. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

variable {M : SimpleGraph (V k)} {p : V k → F2} {b : Bool}

def diff (p : V k → F2) (v : V k) : F2 := initial v + p v

theorem travel {u v : V k} (s : State (graph k) M p) (e : (graph k).Adj u v)
    (a : initial u ≠ initial v) (off : ¬M.Adj u v) : diff p u = diff p v :=
  (show ∀ x y i j : F2, x ≠ y → i ≠ j → x+i = y+j by decide +kernel)
    _ _ _ _ a (s.signs e off)

theorem hold {u v : V k} (s : State (graph k) M p) (e : (graph k).Adj u v)
    (a : initial u = initial v) (d : diff p u = diff p v) : M.Adj u v := by
  unfold diff at d
  rw [a] at d
  exact forced s ⟨e,add_left_cancel d⟩

theorem tie_colour {q : Bool} (s : State (graph k) M p) (y : Y k) {a : F2}
    (l : diff p (post b q (lo y)) = a) (r : diff p (post b q (hi y)) = a) :
    diff p (tie b q y) = a := by
  by_cases z : M.Adj (tie b q y) (post b q (lo y))
  · have ne : ¬ M.Adj (tie b q y) (post b q (hi y)) := by
      intro h
      have u := s.unique z h
      simp [post,lo,hi,Fin.ext_iff] at u
    exact (travel s (near_hi b q y) one_ne_zero ne).trans r
  exact (travel s (near_lo b q y) one_ne_zero z).trans l

theorem next_row (s : State (graph k) M p) {t : Row k} {a : F2}
    (same : ∀ j, diff p (line b t j) = a) (j : I k) :
    M.Adj (line b t j) (line b t (mate t j)) :=
  hold s (rung_line b t j) rfl ((same _).trans (same _).symm)

theorem propagate (s : State (graph k) M p) {a : F2}
    (top : ∀ j, diff p (cap b j) = a)
    (clear : ∀ j, ¬M.Adj (cap b j) (line b (endAt k false) j)) :
    ∀ t j, diff p (line b t j) = a := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro j
    have d : initial (cap b j) ≠ initial (line b (endAt k false) j) := by
      simp [endAt]
    exact (travel s (edge_end b j) d (clear j)).symm.trans (top j)
  | succ t ih =>
    intro j
    have u : t.castSucc.val + 1 = t.succ.val := rfl
    have ne : ¬M.Adj (line b t.castSucc j) (line b t.succ j) := by
      intro e
      have z := s.unique (next_row s ih j) e
      have l := congrArg (level b) z
      simp [line_level] at l
    exact (travel s (edge_line b u j) (clean_line b u j) ne).symm.trans (ih j)

theorem all_signs (s : State (graph k) M p) {a : F2}
    (top : ∀ j, diff p (cap b j) = a)
    (clear : ∀ j, ¬M.Adj (cap b j) (line b (endAt k false) j)) :
    ∀ v, diff p v = a := by
  have E := propagate s top clear
  have far (j : I k) : diff p (cap (!b) j) = a := by
    have d : initial (line b (endAt k true) j) ≠ initial (cap (!b) j) := by
      simp [endAt,h]
    have off : ¬M.Adj (line b (endAt k true) j) (cap (!b) j) := by
      intro e
      have u := s.unique (next_row s (E _) j) e
      simp [line,bar,cap,post] at u
    exact (travel s (through b j) d off).symm.trans (E _ j)
  have posts (u q : Bool) (x : X k) : diff p (post u q x) = a := by
    have z : u = b ∨ u = !b := by cases b <;> cases u <;> decide
    rcases z with rfl|rfl
    · simpa using top (col u q (mid x))
    simpa using far (col (!b) q (mid x))
  rintro (⟨t,j⟩|⟨u,q,x⟩|⟨u,q,y⟩)
  · simpa only [line,index_index,bar] using E (index b t) j
  · exact posts u q x
  exact tie_colour s y (posts u q _) (posts u q _)

theorem freeze (s : State (graph k) M p) {a : F2}
    (top : ∀ j, diff p (cap b j) = a)
    (clear : ∀ j, ¬M.Adj (cap b j) (line b (endAt k false) j)) :
    M = start k := by
  have E := all_signs s top clear
  exact no_extra s (fun t j => hold s (rung t j) rfl ((E _).trans (E _).symm))
    (fun u q y => hold s (crossbar u q y) rfl ((E _).trans (E _).symm))

end
end FourColor.Augment.Local.Ladder
