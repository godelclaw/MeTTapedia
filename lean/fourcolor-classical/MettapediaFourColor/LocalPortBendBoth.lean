import MettapediaFourColor.LocalPortBendBoundary

/-!
# A pentagon at either endpoint always suffices

A pentagonal flank is forced off the rim by the joint colouring
and the actual spherical incidences. The interior exchange
therefore applies without a location hypothesis.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

include sphere g in
theorem exchange (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8)
    (turn : Swap (outsideGraph D v) (row b) a c c' x y)
    (adj : (outsideGraph D v).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (flank : Flank D x y k) :
    Wins (outsideGraph D v) (row b) (move a c x k) ∨
      Wins (outsideGraph D v) (row b) (move (!a) c' x k) := by
  have ring := ordered sphere g b f
  have off := not_on_rim sphere g b five f turn adj seven small flank
  exact opening sphere g ring five adj seven off small flank turn

include sphere g in
theorem progress {r : V → F2} {W : Finset V} (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (state : Narrow G r W)
    (turn : Swap (outsideGraph D v) (row b) a c c' x y)
    (adj : (outsideGraph D v).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (flank : Flank D x y k) : ∃ r', Better G r r' := by
  have finish {d} (win : Wins (outsideGraph D v) (row b) d) : ∃ r', Better G r r' := by
    obtain ⟨q,hq,fill⟩ := win
    obtain ⟨_,_,proper⟩ := (rebuild sphere g b f hq.1).mp fill
    exact gain_of_tait g state (colour sphere g proper)
  exact (exchange sphere g b five f turn adj seven small flank).elim finish finish


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
