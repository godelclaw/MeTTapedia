import MettapediaFourColor.HexTurnMany

/-!
# Exact outside and two alternating triples for each induced pair
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

variable {I : Type} {d : I → Fin 8 → V} {l : V → F2}

def removed (d : I → Fin 8 → V) (w : V) := ∃ i, core (d i) w

variable [Finite V] (geo : WheelGeometricDomain.Data R) (h : ArrayOfPairs R d)
include geo h

theorem ArrayOfPairs.twin (i : I) :
    Twin G (removed d) (d i 0) (d i 1) (d i 2) (d i 4) (d i 6) (d i 5) (d i 7) (d i 3) := by
  have t := row_twin geo (h.chart i)
  have out {w} (no : ¬ core (d i) w) (adj : G.Adj (d i 0) w ∨ G.Adj (d i 1) w) :
      ¬ removed d w := by
    rintro ⟨j,m⟩
    have ne : i ≠ j := by rintro rfl; exact no m
    exact adj.elim (fun e => (h.free _ _ ne _ _ t.inside.1 m).2 e)
      (fun e => (h.free _ _ ne _ _ t.inside.2 m).2 e)
  obtain ⟨a,b,c,u,v,w⟩ := t.outside
  exact ⟨⟨⟨i,t.inside.1⟩,⟨i,t.inside.2⟩⟩,
    ⟨out a (.inl ((t.one _).mpr (by simp))),out b (.inl ((t.one _).mpr (by simp))),
     out c (.inr ((t.two _).mpr (by simp))),out u (.inr ((t.two _).mpr (by simp))),
     out v (.inr ((t.two _).mpr (by simp))),out w (.inl ((t.one _).mpr (by simp)))⟩,
      t.one,t.two⟩

theorem ArrayOfPairs.openings :
    Openings G (removed d) (firstRow ∘ d) (secondRow ∘ d)
      (fun _ => .twins) (core ∘ d) := by
  constructor
  · intro i
    exact ⟨_,_,h.twin geo i,fun _ => Iff.rfl⟩
  · exact fun _ v => v
  intro i j w a b
  by_contra n
  exact (h.free _ _ n _ _ a b).1 rfl

/-- Only the parity of the six outer sites is prescribed. -/
def Bands (d : I → Fin 8 → V) (l : V → F2) :=
  ∀ i j, l (firstRow (d i) j) = 0 ∧ l (secondRow (d i) j) = 1

theorem ArrayOfPairs.alt (val : Bands d l) :
    Alternates (removed d) l (firstRow ∘ d) (secondRow ∘ d) := by
  intro i j
  obtain ⟨a,b,c,u,v,w⟩ := (h.twin geo i).outside
  refine ⟨?_,?_,val i j⟩
  · fin_cases j
    · exact a
    · exact b
    exact c
  fin_cases j
  · exact u
  · exact v
  exact w

end
end FourColor.HexTurn
