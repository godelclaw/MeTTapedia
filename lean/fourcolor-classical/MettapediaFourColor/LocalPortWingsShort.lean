import MettapediaFourColor.LocalPortWingsCover

/-!
# Exclude identifications along paths of at most four edges
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

abbrev Bend (c : Cell) (i j : Label) :=
  AtCell c i ∧ AtCell c j ∧ i ≠ j ∧ ¬Step c i j ∧ ¬Step c j i

abbrev Short (i j : Label) :=
  ∃ a : Cell,
    (base a = i ∧ AtCell a j) ∨
    (AtCell a i ∧ (base a = j ∨ AtCell a j)) ∨
    ∃ b : Cell, Bend a i (base b) ∧
      (AtCell b j ∨ ∃ c : Cell, Bend b (base a) (base c) ∧ AtCell c j)

variable [Finite W] {z : Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart R z) {c : Cell} {i j : Label}
include geo h

theorem Chart.no_chord (b : Bend c i j) : ¬G.Adj (z i) (z j) := by
  obtain ⟨p,q,_,s,t⟩ := b
  intro e
  exact (geo.triangle_facial _ _ _ (h.adj p) e (h.adj q).symm).elim
    (fun x => s (h.lift geo p q x)) (fun x => t (h.lift geo q p x))

theorem Chart.short (ne : i ≠ j) (path : Short i j) : z i ≠ z j := by
  obtain ⟨a,⟨rfl,p⟩|⟨q,rfl|p⟩|⟨b,t,p|⟨d,s,k⟩⟩⟩ := path
  · exact (h.adj p).ne
  · exact (h.adj q).ne.symm
  · exact h.different geo q p ne
  · intro eq
    exact h.no_chord geo t (eq.symm ▸ (h.adj p).symm)
  intro eq
  have chord := geo.four_cycle_chord _ _ _ _ (h.adj t.1).symm (h.adj t.2.1)
    (h.adj s.2.1) (show G.Adj (z (base d)) (z i) from eq.symm ▸ h.adj k)
    (h.different geo t.1 t.2.1 t.2.2.1) (h.different geo s.1 s.2.1 s.2.2.1)
  exact chord.elim (h.no_chord geo t) (h.no_chord geo s)

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
