import MettapediaFourColor.LocalPortPlateCover

/-!
# Labels separated by one turn or a chordless path
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
variable {P : Plate}

variable (P) in
abbrev Bend (c : P.Cell) (i j : P.Label) :=
  P.AtCell c i ∧ P.AtCell c j ∧ i ≠ j ∧ ¬P.Step c i j ∧ ¬P.Step c j i

variable (P) in
abbrev Short (i j : P.Label) :=
  ∃ a : P.Cell,
    (P.base a = i ∧ P.AtCell a j) ∨
    (P.AtCell a i ∧ (P.base a = j ∨ P.AtCell a j)) ∨
    ∃ b : P.Cell, P.Bend a i (P.base b) ∧
      (P.AtCell b j ∨ ∃ c : P.Cell, P.Bend b (P.base a) (P.base c) ∧ P.AtCell c j)

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart P R z) {c : P.Cell} {i j : P.Label}
include geo h

theorem Chart.no_chord (b : P.Bend c i j) : ¬G.Adj (z i) (z j) := by
  obtain ⟨p,q,_,s,t⟩ := b
  intro e
  exact (geo.triangle_facial _ _ _ (h.adj p) e (h.adj q).symm).elim
    (fun x => s (h.lift geo p q x)) (fun x => t (h.lift geo q p x))

theorem Chart.short (ne : i ≠ j) (path : P.Short i j) : z i ≠ z j := by
  obtain ⟨a,⟨rfl,p⟩|⟨q,rfl|p⟩|⟨b,t,p|⟨d,s,k⟩⟩⟩ := path
  · exact (h.adj p).ne
  · exact (h.adj q).ne.symm
  · exact h.different geo q p ne
  · intro eq
    exact h.no_chord geo t (eq.symm ▸ (h.adj p).symm)
  intro eq
  have chord := geo.four_cycle_chord _ _ _ _ (h.adj t.1).symm (h.adj t.2.1)
    (h.adj s.2.1) (show G.Adj (z (P.base d)) (z i) from eq.symm ▸ h.adj k)
    (h.different geo t.1 t.2.1 t.2.2.1) (h.different geo s.1 s.2.1 s.2.2.1)
  exact chord.elim (h.no_chord geo t) (h.no_chord geo s)

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
