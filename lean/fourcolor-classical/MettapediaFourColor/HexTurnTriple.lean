import MettapediaFourColor.HexTurnFinish
import MettapediaFourColor.LocalPortPlatePair

/-!
# A triangle of disagreements forces the four-pentagon disk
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
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)

omit [Finite V] [G.LocallyFinite] in
theorem third_marks (s : WeakField G l) (t : WeakField G r)
    (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (b : G.Adj y u) (d : G.Adj x u) (same : r x = r y) : Mark l r u := by
  have f : l x = l y := common_bit (Ne.symm dx) (same.symm ▸ Ne.symm dy)
  have v := s a b d.symm f
  intro u'
  rw [u'] at v
  exact dy (common_bit v.symm (t a b d.symm same).symm)

include geo
theorem shared_edge (s : WeakField G l) (t : WeakField G r)
    (five : ∀ w, Mark l r w → G.degree w = 5)
    (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y) (same : r x = r y) :
    Plate.Twins G x := by
  obtain ⟨z,o,rfl⟩ := RimAt.around geo (five _ dx) a
  have b : G.Adj (z 0) (z 1) := o.edge geo.triangular 0
  have c : G.Adj (z 0) (z 4) := (o.edge geo.triangular 4).symm
  exact ⟨five _ dx,z 0,z 1,z 4,a,o.spoke 1,o.spoke 4,b,c,o.dist.ne (by decide),five _ dy,
    five _ (third_marks s t dx dy a b (o.spoke 1) same),
    five _ (third_marks s t dx dy a c (o.spoke 4) same)⟩

/-- A triangle of changed sites forces two triangles on four fives:
some edge of the triangle has the same bit at both ends, and both
opposite vertices must change as well. -/
theorem paths_or_twins (s : WeakField G l) (t : WeakField G r)
    (five : ∀ w, Mark l r w → G.degree w = 5) :
    NoTriple G (Mark l r) ∨ ∃ x, Plate.Twins G x := by
  apply or_iff_not_imp_right.mpr
  intro no x y z dx dy dz xy yz zx
  have diff : r x ≠ r y := fun e => no ⟨_,shared_edge geo s t five dx dy xy e⟩
  have diff' : r x ≠ r z := fun e => no ⟨_,shared_edge geo s t five dx dz zx.symm e⟩
  exact no ⟨_,shared_edge geo s t five dy dz yz (common_bit diff diff')⟩

end
end FourColor.HexTurn
