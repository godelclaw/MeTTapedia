import MettapediaFourColor.LocalPortPersistWalk

/-!
# Common repair targets with fixed openings
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

variable {k : ℕ}

theorem repair [Finite W] (ring : Ring G x N) (five : N.card = 5)
    (w : Walk G x N p k q) (last : Round (Hole G x) q r d)
    (miss : ∀ i ∈ N, r i ≠ m) :
    Vertex.Proper G (put x r m) ∧
    ∃ T : Finset W, 3 ≤ T.card + k ∧ T ⊆ choices N p ∧
      ∀ y ∈ T, Vertex.Proper (Spoke G x y) (put x p (p y)) ∧
        Vertex.Route (Spoke G x y) (put x p (p y)) (put x r m) := by
  obtain ⟨T,sz,a,b,h⟩ := retain ring five w
  refine ⟨restore last.last (fun i e => miss i ((ring i).mpr e)),T,sz,a,fun y hy => ?_⟩
  exact ⟨at_spoke ring (source w).1 (Finset.mem_filter.mp (a hy)).2,
    (h y hy).trans (finish ring last miss (Finset.mem_filter.mp (b hy)).2)⟩

/-- No retargeting within the first two saturated transitions. -/
theorem hold [Finite W] (ring : Ring G x N) (five : N.card = 5)
    (w : Walk G x N p k q) (bound : k ≤ 2) :
    ∃ y ∈ choices N p, y ∈ choices N q ∧ Keeps G x p q y := by
  obtain ⟨T,sz,a,b,h⟩ := retain ring five w
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ⟨y,a hy,b hy,h y hy⟩

/-- Each block has one fixed opening. At its junction with the next
block the exterior is identical and the centre assumes the new
singleton colour. -/
inductive Blocks (G : SimpleGraph W) (x : W) (N : Finset W) (p : W → Ink) :
    ℕ → (W → Ink) → Prop
  | start : Blocks G x N p 0 p
  | add {k : ℕ} {u v : W → Ink} {y : W} (a : Blocks G x N p k u)
      (edge : G.Adj x y) (l : y ∈ choices N u) (r : y ∈ choices N v)
      (hu : Vertex.Proper (Spoke G x y) (put x u (u y)))
      (hv : Vertex.Proper (Spoke G x y) (put x v (v y))) (walk : Keeps G x u v y) :
      Blocks G x N p (k+1) v

end
end FourColor.Augment.Local.Port.Dual.Persist
