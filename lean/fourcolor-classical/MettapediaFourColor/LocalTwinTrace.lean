import MettapediaFourColor.LocalTwinConflict

/-!
# Leaving the conflict by a new mark

All three candidates run along the old component of 27. The two
branches have identical vertex partitions but give different answers
on two of these marks. A third, just outside the eight-cycle, works
on both. Each positive answer is a walk. Each negative answer is
a separating set. No final partner is supplied.
-/
namespace FourColor.Augment.Local.TwinCut.Switch
open SimpleGraph Slots Belt Cap Partner Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev Choice := Fin 3
def leftEnd : Choice → V := ![37,28,12]
def rightEnd : Choice → V := ![36,29,16]

private theorem at_first (c : Choice) :
    ReturnSite graph (M 0) (M 1) 27 25 (leftEnd c) (rightEnd c) := by
  have adj : ∀ t, mate 1 (leftEnd t) = rightEnd t := by decide +kernel
  have e : (M 1).Adj (leftEnd c) (rightEnd c) := (adj c) ▸ (valid 1).chosen (leftEnd c)
  have old : (graph \ M 0).Adj (leftEnd c) (rightEnd c) := by
    refine ⟨(paired 0).second.sub e,fun h => ?_⟩
    exact (show ∀ t, mate 0 (leftEnd t) ≠ rightEnd t by decide +kernel) c h.1
  have l : (graph \ M 1).Reachable 27 (leftEnd c) := by
    rw [component]; fin_cases c <;> decide +kernel
  have r : (graph \ M 1).Reachable 25 (rightEnd c) := by
    rw [component]; fin_cases c <;> decide +kernel
  refine ⟨?_,old,l,r,((paired 0).symm.rev.sites geometry
    (fun h => apart 1 h.symm)).mpr ⟨e,.inl ⟨l,r⟩⟩⟩
  rw [component]; fin_cases c <;> decide +kernel

theorem returns (a : Side) (c : Choice) :
    ReturnSite graph (M 0) (M (branch a)) 27 25 (leftEnd c) (rightEnd c) := by
  fin_cases a
  · exact at_first c
  exact (at_first c).transfer geometry (paired 0).rev (paired 1).rev
    ⟨fun h => apart 2 h.symm,fun i => ((two 1).2 i).symm⟩
    (identical 27) (fun h => apart 1 h.symm)

private def bit (a : Side) (c : Choice) :=
  testBitAt slot (mate (branch a)) (leftEnd c) (rightEnd c) 14

private def route (a : Side) (c : Choice) : V → List V → Bool
  | i,[] => i == rightEnd c
  | i,j::rest => decide (graph.Adj i j) && bit a c i j false && route a c j rest

private theorem path {a : Side} {c : Choice} {v : V} {K : SimpleGraph V}
    (p : Partner graph (M (branch a)) K (leftEnd c) (rightEnd c))
    (steps : List V) (ok : route a c v steps) :
    (graph \ K).Reachable v (rightEnd c) := by
  induction steps generalizing v with
  | nil =>
    have eq : v = rightEnd c := by simpa [route] using ok
    exact eq ▸ .refl _
  | cons j rest ih =>
    simp only [route,Bool.and_eq_true,decide_eq_true_eq] at ok
    have read := testBitAt_sound (G := graph) (s := slot) (m := mate (branch a))
      (fun _ t => ⟨t,rfl⟩) geometry p
      ok.1.1 ok.1.2
    have e : (graph \ K).Adj v j := ⟨ok.1.1,fun h => Bool.false_ne_true (read.mp h)⟩
    exact e.reachable.trans (ih ok.2)

private theorem win {a : Side} {c : Choice} (steps : List V)
    (ok : route a c (leftEnd c) steps) :
    Escape graph (leftEnd c) (rightEnd c) (M (branch a)) 1 := by
  obtain ⟨_,q⟩ := (returns a c).2.2.2.2
  exact .step q (.here (path q steps ok))

private def cut (u : ℕ) (v : V) := u.testBit v.val

private theorem lose {a : Side} {c : Choice} (u : ℕ)
    (diff : cut u (leftEnd c) ≠ cut u (rightEnd c))
    (wall : ∀ i t, cut u i ≠ cut u (slot i t) → bit a c i (slot i t) true = true) :
    ¬Escape graph (leftEnd c) (rightEnd c) (M (branch a)) 1 := by
  have site := (returns a c).2.2.2.2
  rw [return_decision geometry (paired a).symm (two a) site]
  obtain ⟨K,q⟩ := site
  rw [safe_eq geometry q ((two a).move (paired a).symm q)]
  have flat : ∀ i j, (graph \ K).Adj i j →
      cut u i = cut u j := by
    intro i j d
    obtain ⟨t,rfl⟩ := cover d.1
    by_contra off
    have read := testBitAt_sound (G := graph) (s := slot) (m := mate (branch a))
      (fun _ t => ⟨t,rfl⟩) geometry q
      d.1 (wall i t off)
    exact d.2 (read.mpr rfl)
  exact fun h => diff (agrees_off flat h)

/-- The same mark succeeds for either phase. The two paths have lengths
five and eleven and use different arcs of the very same spare cycle. -/
theorem common (a : Side) : Escape graph 12 16 (M (branch a)) 1 := by
  fin_cases a
  · exact win (a := 0) (c := 2) [14,34,37,36,16] (by decide +kernel)
  exact win (a := 1) (c := 2) [14,13,9,11,30,33,35,34,37,36,16] (by decide +kernel)

/-- Sites in columns zero and one lead to opposite outcomes.
Column two is a robust choice. -/
theorem table (a : Side) (c : Choice) :
    Escape graph (leftEnd c) (rightEnd c) (M (branch a)) 1 ↔
      c = 2 ∨ c.val = a.val := by
  fin_cases a <;> fin_cases c
  · exact iff_of_true (win [34,14,12,16,36] (by decide +kernel)) (by decide)
  · exact iff_of_false (lose 0x1da000d0a (by decide +kernel) (by decide +kernel)) (by decide)
  · exact iff_of_true (common 0) (by decide)
  · exact iff_of_false (lose 0x710d3c0017000 (by decide +kernel) (by decide +kernel)) (by decide)
  · exact iff_of_true (win [31,32,30,33,13,14,12,16,36,37,34,35,46,47,48,44,45,43,29]
      (by decide +kernel)) (by decide)
  exact iff_of_true (common 1) (by decide)

theorem one_beyond :
    ¬allowed 12 16 ∧ graph.Adj 12 (spare 6) ∧
    ∀ K, Partner graph (M 0) K 25 27 →
      Site graph K 12 16 ∧ Escape graph 12 16 K 1 := by
  refine ⟨?_,by decide +kernel,fun K p => ?_⟩
  · unfold allowed region
    rw [Sym2.eq_iff]
    decide +kernel
  rcases only p with rfl|rfl
  · exact ⟨(returns 0 2).2.2.2.2,common 0⟩
  exact ⟨(returns 1 2).2.2.2.2,common 1⟩

theorem finish (a : Side) : Success graph (M (branch a)) := by
  obtain ⟨K,q⟩ := (returns a 2).2.2.2.2
  exact ⟨12,16,K,q,common a⟩

theorem colour : TaitColorable graph := (finish 0).colour geometry

end FourColor.Augment.Local.TwinCut.Switch
