import MettapediaFourColor.LocalPortSeamInstall
import MettapediaFourColor.LocalPortSeamRelease
import MettapediaFourColor.LocalPortFloodDecagon
import MettapediaFourColor.LocalPortTenRegion

/-!
# The annulus in an embedded graph

The decagon is read from the rotation system. Any other sites that
are still open must avoid these ten positions. They can otherwise
have arbitrary connections to the exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel Height.Flood
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (five : G.degree d.fst = 5)
  (six : ∀ i : Index 0, G.degree (petal R d (-i)) = 6)
  {q p : W → Ink} {s : Finset W}

local notation "rim" => decagon.z geo d five six decagon_order
local notation "hole" => Wheel.core G d.fst

theorem rim_of_petals {w : Word 10} {x : Word 5} (a : Petals w x) :
    decagon.Rim w x := by
  intro i
  have ⟨f,l,c,b⟩ := a i
  refine ⟨f,fun j => ?_⟩
  have key : ∀ i : Index 0, ∀ j : Fin (decagon.width i + 1),
      decagon.slot i j.val = seam i ∨ decagon.slot i j.val = hat i ∨
      decagon.slot i j.val = seam (i+1) := by decide +kernel
  rcases key i j with e|e|e
  · exact l.trans_eq (congrArg w e.symm)
  · exact c.trans_eq (congrArg w e.symm)
  exact b.trans_eq (congrArg w e.symm)

theorem trace {S : W → Prop}
    (cut : Divides (Wheel.puncture G d.fst) rim) (far : ∀ i, ¬S (rim i))
    (ok : Vertex.Proper (Moment.erase G (fun i => i ∈ hole ∨ S i)) p) :
    ∃ r, Vertex.Route (Moment.erase G (fun i => i ∈ hole ∨ S i)) p r ∧
      Vertex.Proper (Moment.erase G (fun i => i = d.fst ∨ S i)) r := by
  let J := Moment.erase G (fun i => i ∈ hole ∨ S i)
  have disc : Divides J rim := by
    intro w a i h
    obtain ⟨j,ne,y,m,c,k⟩ := cut w a i h
    refine ⟨j,ne,y,m,?_,k⟩
    exact fun _ _ e => c ⟨(not_or.mp e.1).1,(not_or.mp e.2.1).1,e.2.2⟩
  have b := decagon_band geo d five six
  have outer (i) := not_or.mpr (And.intro (b.outer i) (far i))
  have around (i) : J.Adj (rim i) (rim (i+1)) :=
    ⟨outer _,outer _,b.edge (.inl rfl)⟩
  obtain ⟨q,e,x,h⟩ := release disc around ok
  obtain ⟨r,l,z,_⟩ := Wheel.Layout.installRim geo d five decagon six decagon_order
    (Vertex.route_proper ok e) (rim_of_petals h)
  exact ⟨r,e.trans l,z⟩

open Moment Moment.Pentads

theorem centre (cut : Divides (Wheel.puncture G d.fst) rim)
    (inside : ∀ i ∈ hole, i ∈ s)
    (path : Vertex.Route (erase G (· ∈ s)) p q)
    (ok : Vertex.Proper (Wheel.puncture G d.fst) q) :
    Arrives G s p d.fst := by
  have ready : Vertex.Proper (erase G (fun i => i ∈ hole ∨ False)) q :=
    fun _ _ e => ok ⟨(not_or.mp e.1).1,(not_or.mp e.2.1).1,e.2.2⟩
  obtain ⟨r,e,f⟩ := trace geo d five six cut (S := fun _ => False) (fun _ => id) ready
  refine ⟨r,path.trans ?_,?_⟩
  · refine Vertex.restrict (G := erase G (· ∈ s)) id ?_ ready e
    intro i j h
    exact ⟨not_or.mpr ⟨mt (inside _) h.1,id⟩,
      not_or.mpr ⟨mt (inside _) h.2.1,id⟩,h.2.2⟩
  intro i j h
  exact f ⟨not_or.mpr ⟨mt Finset.mem_singleton.mpr h.1,id⟩,
    not_or.mpr ⟨mt Finset.mem_singleton.mpr h.2.1,id⟩,h.2.2⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
