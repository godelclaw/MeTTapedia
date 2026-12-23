import MettapediaFourColor.LocalCapJoint

/-!
# Two geometric exits on the sphere with 52 vertices

After the first move we only specify walks, two pentagons and a set
closed outside the retained matching. Neither proof reads the table
of finishing partners. Vertex lists name the spare cycles in order
of vertex number.
-/
namespace FourColor.Augment.Local.TwinCut
open SimpleGraph Slots Belt Cap Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

private theorem away {i j b : V} {s : Side} (h : List V)
    (flat : ∀ v t, slot v t ≠ other s 3 v → h.contains v = h.contains (slot v t))
    (l : h.contains i ≠ h.contains b) (r : h.contains j ≠ h.contains b) :
    ¬either graph (nextField s 3) i j b := by
  have w : Valid graph (other s 3) := by
    intro v
    obtain ⟨_,e⟩ := (paired s 3).second.hit v
    rw [e.1]
    exact ⟨(paired s 3).second.sub e,e.2.1⟩
  have z := cover.flat (c := h.contains) w flat
  exact fun e => e.elim (fun t => l (agrees_off z t)) (fun t => r (agrees_off z t))

private def follows (s : Side) (v : V) : V → List V → Bool
  | i,[] => i == v
  | i,j::rest => decide (graph.Adj i j ∧ other s 3 i ≠ j) && follows s v j rest

private theorem walk_off {s : Side} {u v : V} (steps : List V) (ok : follows s v u steps) :
    (graph \ nextField s 3).Reachable u v := by
  induction steps generalizing u with
  | nil =>
    have eq : u = v := by simpa [follows] using ok
    exact eq ▸ .refl _
  | cons j rest ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e : (graph \ nextField s 3).Adj u j := ⟨ok.1.1,fun f => ok.1.2 f.1⟩
    exact e.reachable.trans (ih ok.2)

theorem left_open : Cap.Opening graph (nextField 0 3) 10 27 := by
  refine ⟨7,6,15,⟨?_,.inr ⟨?_,?_⟩⟩,?_,?_⟩
  · change other 0 3 7 = 6 ∧ other 0 3 6 = 7 ∧ (7 : V) ≠ 6
    decide +kernel
  · exact walk_off [3,1,0,5,6] (by decide +kernel)
  · exact walk_off [25,8,7] (by decide +kernel)
  · refine ⟨⟨19,20,17,?_⟩,5,18,17,?_⟩ <;> decide +kernel
  exact away [15,16,18,36,37,38,39,41,42,47,48,49,50,51]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem right_open : Cap.Opening graph (nextField 1 3) 19 20 := by
  refine ⟨22,24,40,⟨?_,.inr ⟨?_,?_⟩⟩,?_,?_⟩
  · change other 1 3 22 = 24 ∧ other 1 3 24 = 22 ∧ (22 : V) ≠ 24
    decide +kernel
  · exact walk_off [21,23,24] (by decide +kernel)
  · exact walk_off [22] (by decide +kernel)
  · refine ⟨⟨39,49,41,?_⟩,23,42,41,?_⟩ <;> decide +kernel
  exact away [25,26,27,28,29,31,40,42,43,44,45,51]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem openings (s : Side) :
    ∃ u v, Partner graph (field s) (nextField s 3) u v ∧
      Cap.Opening graph (nextField s 3) u v := by
  fin_cases s
  · exact ⟨10,27,paired 0 3,left_open⟩
  exact ⟨19,20,paired 1 3,right_open⟩

theorem finish_by_corner (s : Side) : Success graph (nextField s 3) := by
  obtain ⟨_,_,p,w⟩ := openings s
  exact w.finish geometry p.symm

theorem separate_choices_fail (s : Side) :
    ∃ u v, Partner graph (field s) (nextField s 3) u v ∧
      ∃ a b d e, PhaseClash graph (nextField s 3) u v a b d e := by
  obtain ⟨_,_,p,w⟩ := openings s
  exact ⟨_,_,p,w.clash geometry p.symm⟩

theorem colour_by_corner : TaitColorable graph :=
  (finish_by_corner 0).colour geometry

end FourColor.Augment.Local.TwinCut
