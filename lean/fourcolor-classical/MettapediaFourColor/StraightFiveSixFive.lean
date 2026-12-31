import MettapediaFourColor.LocalPortFiveSixFiveReal
import MettapediaFourColor.StraightSlope

/-!
# Both directions of a five, six, five sector on the actual sphere

The planar cuts come from the connected patch on the given
sphere. Both inequalities count openings in one exterior class.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

include g geo

open Port.Dual.Rolling.FiveSixFive

theorem sector_disk {z : Fin 9 → Face D} {f : Fin 4 → Face D} (rows : Rows R z f)
    (j : Fin 9) :
    PlanarCuts (erase H (inner f)) (fun l => z (j+l)) := by
  refine planar_disk D sph uniq g (h := f 0) ⟨0,rfl⟩ (rows.hub.spoke 0) rows.star
    (fun _ _ e => add_left_cancel (rows.ext geo e)) (by decide)
    (fun _ => rows.far geo _) ?_ ?_
  · intro l
    rw [← add_assoc]
    exact rows.sectors _
  · intro a s t ha hs ht c
    obtain ⟨l,u,v⟩ := rows.account a s t ha hs ht c
    exact ⟨l-j,by rw [add_sub_cancel, u],by rw [← add_assoc,add_sub_cancel,v]⟩

variable {h : Face D} {b : Fin 7 → Face D} (rim : RimAt (Port.Height.Flood.turn D sph uniq) h b)
  (dx : (dual D sph).degree (b 0) = 5)
  (dy : (dual D sph).degree (b 1) = 6)
  (dz : (dual D sph).degree (b 2) = 5)
include rim dx dy dz

theorem sector_prices {P : (Face D → Ink) → Prop}
    (fail : Rolling.Failure (erase H (inner (centres h b))) H P) :
    9 * Moment.count P H h (b 0) ≤ 4 * (Moment.count P H h (b 3) + Moment.count P H h (b 4)) ∧
    9 * Moment.count P H h (b 2) ≤ 4 * (Moment.count P H h (b 6) + Moment.count P H h (b 5)) := by
  obtain ⟨z,rows,e₅,e₆,e₇,e₈⟩ := read_rows geo rim dx dy dz
  have disk : PlanarCuts (erase H (inner (centres h b))) z := by
    simpa only [zero_add] using sector_disk D sph uniq g geo rows 0
  have flip : PlanarCuts (erase H (inner (centres h b))) (z ∘ revZ) := by
    simpa only [Function.comp_def,revZ,sub_eq_add_neg] using
      (sector_disk D sph uniq g geo rows 4).reverse
  rw [← e₅,← e₆,← e₇,← e₈]
  constructor
  · exact nine_four (rows.real geo) disk (fun i j _ _ e => rows.ext geo e) fail
  · have inj : Function.Injective revZ :=
      fun i j eq => sub_right_inj.mp eq
    exact nine_four (reflected (rows.real geo)) flip
      (fun i j _ _ e => inj (rows.ext geo e)) fail

theorem sector_advance {p : Face D → Ink} (start : Defect H h (b 0) p) :
    let E := erase H (inner (centres h b))
    let P := Vertex.Route E p
    (∃ q, P q ∧ Vertex.Proper H q) ∨ ∃ i q,
      (i = 3 ∨ i = 4) ∧ Moment.count P H h (b 0) < Moment.count P H h (b i) ∧
      Defect H h (b i) q ∧ P q := by
  obtain ⟨z,rows,e₅,e₆,_,_⟩ := read_rows geo rim dx dy dz
  have disk : PlanarCuts (erase H (inner (centres h b))) z := by
    simpa only [zero_add] using sector_disk D sph uniq g geo rows 0
  rcases Rolling.FiveSixFive.advance (rows.real geo) disk (fun i j _ _ e => rows.ext geo e)
    (.orbit _ p) start .refl with done|⟨i,q,good⟩
  · exact .inl done
  · right
    fin_cases i
    · exact ⟨3,q,.inl rfl,by rw [← e₅]; exact good⟩
    · exact ⟨4,q,.inr rfl,by rw [← e₆]; exact good⟩

end
end Sphere
end FourColor.Augment.Local.Straight
