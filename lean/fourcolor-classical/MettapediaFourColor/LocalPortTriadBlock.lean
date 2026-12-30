import MettapediaFourColor.LocalPortTriadCircuit

/-!
# Restrictions on every triple over a disk that has no completion
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {x : Face D} {z : Fin 5 → Face D} {p q r : Face D → Ink}

open Moment.Chamber.SideBit.Junction

def Block (D : Data G) (H : SimpleGraph (Face D)) (x : Face D) (z : Fin 5 → Face D) :=
    ∀ ⦃p q r⦄, Triple H x z p q r →
      (∃ i j, i ≠ j ∧ Unanimous D x p q r i ∧ Unanimous D x p q r j) ∧
      ∀ a : Ink, a ≠ 0 → ∃ u, Trip (Demands (holeAt H x) z p q r a) u u 1

include sphere g read

theorem limit (k : Blink.Disk H x z) (no : ¬ ∃ c, Vertex.Proper H c) :
    Block D H x z := by
  intro p q r t
  refine ⟨(pair sphere g read k t).resolve_left ?_,?_⟩
  · exact fun ⟨c,u,_⟩ => no ⟨c,u⟩
  intro a nz
  by_contra miss
  have b : Moment.Chamber.SideBit.Junction.Balanced (Demands (holeAt H x) z p q r a) := by
    intro v d h
    rcases (show ∀ j : F2, j = 0 ∨ j = 1 by decide +kernel) d with e|e
    · exact e
    exact (miss ⟨v,e ▸ h⟩).elim
  obtain ⟨p',_,s,l⟩ := update t nz b
  obtain ⟨c,h,_⟩ := assemble sphere g read k.toRing k.cycle s l
  exact no ⟨c,h⟩

theorem blocked (k : Blink.Disk H x z) (o : Face D → Ink) (ok : Vertex.Proper (holeAt H x) o) :
    (∃ c, Vertex.Proper H c) ∨
      (∀ j, ∃ p, Choice H x z o j p) ∧ Block D H x z := by
  apply or_iff_not_imp_left.mpr
  intro no
  have h : Cannot H x o := fun ⟨c,_,b⟩ => no ⟨c,b⟩
  exact ⟨cover k ok h,limit sphere g read k no⟩

theorem repair (k : Blink.Disk H x z) (t : Triple H x z p q r) {a : Ink} (nz : a ≠ 0)
    (b : Moment.Chamber.SideBit.Junction.Balanced (Demands (holeAt H x) z p q r a)) :
    ∃ p' c, Vertex.Route (holeAt H x) p p' ∧ Triple H x z p' q r ∧
      Vertex.Proper H c ∧ ∀ ⦃i j⦄, H.Adj i j → c i + c j = edge x p' q r i j := by
  obtain ⟨p',h,s,l⟩ := update t nz b
  obtain ⟨c,ok,t'⟩ := assemble sphere g read k.toRing k.cycle s l
  exact ⟨p',c,h,s,ok,t'⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
