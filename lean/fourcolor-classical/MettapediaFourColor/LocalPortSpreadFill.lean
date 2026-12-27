import MettapediaFourColor.LocalPortSpreadMesh

/-!
# Colour the entire refinement with zero at all original vertices
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y z : V}

variable {U : Type} {endPt : G.Dart → U} {f : Place V → Place V → ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem different (t : Palette (offers G p) 3 f) {i j : Point G p U}
    (h : Join p endPt i j) :
    tint p f i ≠ tint p f j := by
  cases h with
  | ray d | other d =>
    rw [tint_mid t]
    exact (bright _).symm
  | corner d e same diff =>
    rw [tint_mid t,tint_mid t,same]
    have a : G.Adj e.fst d.snd := same ▸ d.adj
    exact fun eq => diff (inject t a e.adj eq)
  | lens d mark =>
    rw [tint_mid t,tint_mid t]
    exact fun eq => (reverse t d.adj).mp eq mark

theorem refine_all (reg : Regular G) (p : V → F2) (endPt : G.Dart → U) :
    ∃ c, Vertex.Proper (mesh p endPt) c ∧
      (∀ i, c (.inl i) = 0) ∧ (∀ d : G.Dart, c (mid p d) ≠ 0) ∧
      ∀ d : G.Dart, c (mid p d) = c (mid p d.symm) ↔ p d.fst ≠ p d.snd := by
  obtain ⟨f,t⟩ := choose reg p
  refine ⟨tint p f,?_,fun _ => rfl,?_,?_⟩
  · intro i j h
    exact ((fromRel_adj _ _ _).mp h).2.elim
      (different t) (fun u => (different t u).symm)
  · intro d
    rw [tint_mid t]
    exact bright _
  intro d
  rw [tint_mid t,tint_mid t]
  exact reverse t d.adj

end Sheets

end
end FourColor.Augment.Local.Port.Height
