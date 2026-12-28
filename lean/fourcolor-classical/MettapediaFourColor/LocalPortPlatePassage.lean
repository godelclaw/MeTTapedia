import MettapediaFourColor.LocalPortPlateShort
import MettapediaFourColor.ShortBoundaryFive

/-!
# Distinguishing boundary sites along a path with four interior vertices

Identifying the ends would induce a pentagon. Its centre must
occupy one position on the third interior link, adjacent in that
link to both path neighbours. A straight passage forbids this.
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


def NextTo (P : Plate) (c : P.Cell) (i j : P.Label) :=
  P.Step c i j ∨ P.Step c j i

def StraightAt (P : Plate) (c : P.Cell) (i j : P.Label) :=
  ∀ s : Fin (P.count c), ¬(P.NextTo c i (P.tip c s) ∧ P.NextTo c j (P.tip c s))

def Passage (P : Plate) (i j : P.Label) :=
  ∃ a b : P.Cell, P.Bend a i (P.base b) ∧ ∃ c : P.Cell,
    P.Bend b (P.base a) (P.base c) ∧ ∃ d : P.Cell,
    P.Bend c (P.base b) (P.base d) ∧ P.Bend d (P.base c) j ∧
    P.StraightAt c (P.base b) (P.base d)

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart P R z) {c : P.Cell} {i j : P.Label}
include geo h

theorem Chart.next_to (p : P.AtCell c i) (q : P.AtCell c j)
    (e : G.Adj (z i) (z j)) : P.NextTo c i j := by
  rcases geo.triangle_facial _ _ _ (h.adj p) e (h.adj q).symm with u|u
  · exact .inl (h.lift geo p q u)
  exact .inr (h.lift geo q p u)

theorem Chart.passage (path : P.Passage i j) : z i ≠ z j := by
  rintro eq
  obtain ⟨a,b,u,c,v,d,w,r,straight⟩ := path
  have far : ¬G.Adj (z (P.base a)) (z (P.base d)) := by
    intro e
    have := geo.four_cycle_chord _ _ _ _ (h.adj u.2.1) (h.adj v.2.1)
      (h.adj w.2.1) e.symm (h.different geo v.1 v.2.1 v.2.2.1)
      (h.different geo w.1 w.2.1 w.2.2.1)
    exact this.elim (h.no_chord geo v) (h.no_chord geo w)
  have last : G.Adj (z (P.base d)) (z i) := eq.symm ▸ h.adj r.2.1
  obtain ⟨C,_,_,b2,c3,d4⟩ := FourColor.ShortBoundary.induced_five
    (h.adj u.1).symm (h.adj u.2.1) (h.adj v.2.1) (h.adj w.2.1) last
    (fun e => h.no_chord geo u e.symm)
    (fun e => h.no_chord geo v e.symm)
    (fun e => h.no_chord geo w e.symm)
    (fun e => h.no_chord geo r (eq ▸ e.symm)) far
  obtain ⟨t,_,cone⟩ := geo.five_filling C
  have tb : G.Adj t (z (P.base b)) := b2 ▸ cone 2
  have tc : G.Adj t (z (P.base c)) := c3 ▸ cone 3
  have td : G.Adj t (z (P.base d)) := d4 ▸ cone 4
  obtain ⟨s,rfl⟩ := h.cover geo tc.symm
  exact straight s ⟨h.next_to geo w.1 ⟨s,rfl⟩ tb.symm,
    h.next_to geo w.2.1 ⟨s,rfl⟩ td.symm⟩

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
