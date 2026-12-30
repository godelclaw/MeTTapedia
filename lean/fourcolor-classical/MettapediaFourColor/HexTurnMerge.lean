import MettapediaFourColor.HexTurnPlans

/-!
# Merging arbitrary half fields on an induced matching of adjacent pentagons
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

open FourColor.Augment.Local.Port.Dual

variable {I : Type} {d : I → Fin 8 → V} {l r : V → F2}

/-- A one-sided extension of given exterior bits. -/
def HalfExtension (G : SimpleGraph V) (D : V → Prop) (l : V → F2) (c : F2) :=
  ∃ t, AgreeOff D l t ∧ HalfField G t c

omit [G.LocallyFinite] in
theorem Reserved.half {D : V → Prop} (h : Reserved G D l) (c : F2) :
    HalfExtension G D l c := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,fun x w => (e x w).symm,hp.half_field c⟩

/-- Only the disks whose two assignments differ require separation.
The order here starts at the common neighbour carrying zero. -/
def PlaneAt (G : SimpleGraph V) (z : Fin 8 → V) :=
  Divides (removeSites G (core z)) (rim (firstRow z) (secondRow z))

variable [Finite V] [Finite I] (geo : WheelGeometricDomain.Data R)
  (h : ArrayOfPairs R d)
include geo h

/-- The reconstruction preserves the common first bits, including
those in the *interior* of any disk where the proposals agree. -/
theorem ArrayOfPairs.merge
    (plane : ∀ i, PlaneAt G (faceZero l (d i)))
    (f : HalfField G l 0) (g : HalfField G r 1) (a : AgreeOff (removed d) l r) :
    Reserved G (fun x => l x ≠ r x) l := by
  have v := h.changed geo f.1 g.1 a
  have b := (h.orient l).active l r
  have joined := (b.openings geo).factor (b.alt geo v.band) (fun i => plane i.val)
  obtain ⟨p,hp,e⟩ := joined.mpr ⟨v.left geo b f,v.right geo b g⟩
  exact ⟨p,hp,fun x w => e x (fun t => w (v.different x t))⟩

/-- Exact factorisation for arbitrary prescribed exterior bits.
The assignments to the centres can be made independently. -/
theorem ArrayOfPairs.halves
    (plane : ∀ t i, PlaneAt G (faceZero t (d i))) :
    Reserved G (removed d) l ↔ HalfExtension G (removed d) l 0 ∧
      HalfExtension G (removed d) l 1 := by
  refine ⟨fun z => ⟨z.half 0,z.half 1⟩,?_⟩
  rintro ⟨⟨u,eu,f⟩,v,ev,g⟩
  have off : AgreeOff (removed d) u v := fun x w => (eu x w).symm.trans (ev x w)
  obtain ⟨p,hp,e⟩ := h.merge geo (plane u) f g off
  exact ⟨p,hp,fun x w => (e x (fun t => t (off x w))).trans (eu x w).symm⟩

end
end FourColor.HexTurn
