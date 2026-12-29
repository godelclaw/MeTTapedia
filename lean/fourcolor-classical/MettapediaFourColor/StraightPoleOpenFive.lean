import MettapediaFourColor.StraightPoleClusterGain

/-!
# Opening a pair incident with a five suffices for the cluster argument

Only these pairs are used. The required exterior fields may depend on
the selected pair. Within a repair, the exchanges start from one field.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual Parallel.Ternary.Window Fin.NatCast

def OpensFive (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃v x⦄, G.Adj v x → G.degree x = 5 →
    ∃ p : W → Ink, ∀ ⦃i j⦄, G.Adj i j → i ≠ v → j ≠ v → i ≠ x → j ≠ x → p i ≠ p j

omit [Finite W] in
theorem OpensFive.wheel (op : OpensFive G) (a : G.Adj v x)
    (dx : G.degree x = 5) : ∃ p, Vertex.Proper (Wheel.puncture G v) p := by
  obtain ⟨p,h⟩ := op a dx
  exact ⟨p,fun _ _ e => h e.2.2 (fun t => e.1 (.inl t)) (fun t => e.2.1 (.inl t))
    (fun t => e.1 (.inr (t.symm ▸ a))) (fun t => e.2.1 (.inr (t.symm ▸ a)))⟩

omit [Finite W] in
theorem OpensFive.arc (op : OpensFive G) (a : G.Adj v y)
    (b : G.Adj v x) (ne : x ≠ y) (dx : G.degree x = 5) :
    ∃ p, Vertex.Proper (Arc.graph G v y) p := by
  obtain ⟨p,h⟩ := op b dx
  refine ⟨p,fun _ _ e => h e.2.2 ?_ ?_ ?_ ?_⟩
  · rintro rfl
    exact e.1 ⟨.inl rfl,a.ne⟩
  · rintro rfl
    exact e.2.1 ⟨.inl rfl,a.ne⟩
  · rintro rfl
    exact e.1 ⟨.inr b,ne⟩
  · rintro rfl
    exact e.2.1 ⟨.inr b,ne⟩

include geo in
theorem OpensFive.window (op : OpensFive G) (disks : MultiDisks geo)
    {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (f : Index n → ℕ) (win : Works f) (one : f 1 = 5) (j : Index n)
    (hit : Matches f (fun i => G.degree (petal R d (-(j + i))))) :
    ∃ q, Vertex.Proper G q := by
  let e := WheelNeighborhood.around R d (-j).val
  have first : e.fst = d.fst := WheelNeighborhood.around_fst R d _
  have deg : G.degree e.fst = n + 5 := by rw [first,num]
  have read : Matches f (fun i => G.degree (petal R e (-i))) := by
    intro i
    dsimp only [e]
    rw [petal_turn geo d num (-j) (-i),show -j + -i = -(j + i) by abel]
    exact hit i
  have small : G.degree (petal R e (-(1 : Index n))) = 5 :=
    ((read 1).resolve_left (by simp [one])).trans one
  obtain ⟨p,h⟩ := op (petal_adjacent R e _) small
  have hi : keeps f 1 = false := by simp [keeps,one]
  have ok : Vertex.Proper (MultiArc.graph (keeps f) R e) p := fun _ _ a =>
    h a.2.2 (fun t => a.1 (.inl t)) (fun t => a.2.1 (.inl t))
      (fun t => a.1 (.inr ⟨_,hi,t⟩)) (fun t => a.2.1 (.inr ⟨_,hi,t⟩))
  obtain ⟨_,plan,solves,_⟩ := win
  obtain ⟨q,_,proper⟩ := multi_from geo e deg disks plan solves (window_width geo e read) ok
  exact ⟨q,proper⟩

end
end FourColor.Augment.Local.Straight.Surround
