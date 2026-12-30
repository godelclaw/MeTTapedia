import MettapediaFourColor.LocalPortExchangeDouble
import MettapediaFourColor.LocalPortTollSelect
import MettapediaFourColor.HexTurnFactor

/-!
# Recognizing opened pairs directly from the spherical rotation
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

def firstRow (z : Fin 8 → V) : Fin 3 → V := ![z 2,z 4,z 6]
def secondRow (z : Fin 8 → V) : Fin 3 → V := ![z 5,z 7,z 3]
def core (z : Fin 8 → V) (x : V) := x = z 0 ∨ x = z 1

theorem read_rim (z : Fin 8 → V) :
    rim (firstRow z) (secondRow z) = z ∘ disk.rim := by
  funext i
  fin_cases i <;> rfl

theorem read_inside (z : Fin 8 → V) : core z = disk.support z := by
  funext w
  apply propext
  constructor
  · rintro (rfl|rfl)
    · exact ⟨(0 : Fin 2),rfl⟩
    exact ⟨(1 : Fin 2),rfl⟩
  rintro ⟨i,rfl⟩
  change Fin 2 at i
  fin_cases i
  · exact .inl rfl
  exact .inr rfl

variable [Finite V] (geo : WheelGeometricDomain.Data R) (h : disk.Chart R z)
include geo h

theorem rowX (w : V) : G.Adj (z 0) w ↔
    w = z 1 ∨ w = z 2 ∨ w = z 4 ∨ w = z 5 ∨ w = z 3 := by
  constructor
  · intro e
    obtain ⟨i,rfl⟩ := h.cover geo (c := (0 : Fin 2)) e
    change Fin 5 at i
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr rfl)))
    exact .inr (.inl rfl)
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact h.adj (c := (0 : Fin 2)) (i := (1 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (0 : Fin 2)) (i := (2 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (0 : Fin 2)) (i := (4 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (0 : Fin 2)) (i := (5 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (0 : Fin 2)) (i := (3 : Fin 8)) (by decide +kernel)

theorem rowY (w : V) : G.Adj (z 1) w ↔
    w = z 0 ∨ w = z 2 ∨ w = z 6 ∨ w = z 5 ∨ w = z 7 := by
  constructor
  · intro e
    obtain ⟨i,rfl⟩ := h.cover geo (c := (1 : Fin 2)) e
    change Fin 5 at i
    fin_cases i
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr rfl)))
    exact .inr (.inr (.inl rfl))
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact h.adj (c := (1 : Fin 2)) (i := (0 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (1 : Fin 2)) (i := (2 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (1 : Fin 2)) (i := (6 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (1 : Fin 2)) (i := (5 : Fin 8)) (by decide +kernel)
  · exact h.adj (c := (1 : Fin 2)) (i := (7 : Fin 8)) (by decide +kernel)

theorem row_twin :
    Twin G (core z) (z 0) (z 1) (z 2) (z 4) (z 6) (z 5) (z 7) (z 3) := by
  have off (i) : ¬ core z (z (disk.rim i)) := by rw [read_inside]; exact h.outside geo room i
  exact ⟨⟨.inl rfl,.inr rfl⟩,⟨off (0 : Fin 6),off (2 : Fin 6),off (4 : Fin 6),
     off (3 : Fin 6),off (5 : Fin 6),off (1 : Fin 6)⟩,rowX geo h,rowY geo h⟩

end
end FourColor.HexTurn
