import MettapediaFourColor.HexTurnTurning
import MettapediaFourColor.HexTurnOneString

/-!
# Freeing the degree-five sites and keeping the high palette bits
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

/-- Search over exposed pentagon strings using only a single palette
and ordinary parity constraints between components of the old side. -/
def Reroute (G : SimpleGraph V) [G.LocallyFinite] (l p : V → F2) (x y : V) :=
  ∃ A, Turning G l A ∧ RepairCut G l (turnOver l A) p x y

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (disks : DiskCuts R) (d : Fault G l p x y)

include geo disks d

theorem Fault.restore (z : Reroute G l p x y) :
    Reserved G (fun i => G.degree i = 5) l := by
  obtain ⟨A,t,k⟩ := z
  have h := t.works d.side.1
  obtain ⟨f,w,a⟩ := (d.cut_iff geo h disks).mp k
  refine ⟨f,w,?_⟩
  intro i high
  have m : l i = turnOver l A i := Classical.byContradiction fun e => high (h.deg e)
  exact (a.1 _ m).trans m.symm

/-- In the absence of the four-pentagon alternative, this tests the
entire fibre over the first bits of all vertices of degree above five. -/
theorem Fault.reroute_iff (no : ∀ i, ¬ Plate.Twins G i) :
    Reroute G l p x y ↔ Reserved G (fun i => G.degree i = 5) l := by
  refine ⟨d.restore geo disks,?_⟩
  rintro ⟨f,w,e⟩
  let a := fun i => (f i).1
  have m (i : V) (u : Mark l a i) : G.degree i = 5 := by
    by_contra v
    exact u (e i v).symm
  have ok : Wires G l a := ⟨d.side.1,w.weak_field,fun _ => m _,
    (paths_or_twins geo d.side.1 w.weak_field m).resolve_right (fun ⟨i,t⟩ => no i t)⟩
  refine ⟨Mark l a,ok.turning geo,?_⟩
  rw [turn_marks, d.cut_iff geo ok disks]
  have t : Aligned G l a a := ⟨fun _ _ => rfl,fun _ _ i j z => ok.stripe geo i j z⟩
  exact ⟨f,w,t⟩

theorem Fault.half_iff (no : ∀ i, ¬ Plate.Twins G i) :
    Reroute G l p x y ↔
      ∃ r, HalfField G r 1 ∧ ∀ i, l i ≠ r i → G.degree i = 5 := by
  constructor
  · intro z
    obtain ⟨f,w,e⟩ := d.restore geo disks z
    exact ⟨_,w.half_field 1,fun i a => Classical.byContradiction fun k => a (e i k).symm⟩
  rintro ⟨r,k,five⟩
  have ok : Wires G l r := ⟨d.side.1,k.1,fun _ => five _,
    (paths_or_twins geo d.side.1 k.1 five).resolve_right (fun ⟨i,t⟩ => no i t)⟩
  refine ⟨Mark l r,ok.turning geo,?_⟩
  rw [turn_marks, d.cut_iff geo ok disks]
  have a : Aligned G l r l := ⟨fun _ e => e,fun _ _ i j z => ok.old_stripe geo i j z⟩
  have b : Aligned G l r r := ⟨fun _ _ => rfl,fun _ _ i j z => ok.stripe geo i j z⟩
  obtain ⟨f,w,e,_⟩ := ok.arrange geo disks a b d.side k
  exact ⟨f,w,e⟩

end
end FourColor.HexTurn
