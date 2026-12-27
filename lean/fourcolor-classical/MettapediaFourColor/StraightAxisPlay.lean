import MettapediaFourColor.LocalPortAxesDisk
import MettapediaFourColor.StraightAxisReturn
import MettapediaFourColor.LocalPortMomentGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A reflected field gives two defects and five more moves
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

variable {h x : Face D} {z : Fin 6 → Face D} {p : Face D → Ink}

include g geo

theorem play (sel : Selected R x h p) :
    (∃ (s : Strip H 1), s.c 0 = x ∧ s.c 1 = h ∧ s.Finish p) ∨ Reversed R x h p := by
  obtain ⟨s,t,a,b,f,ok,e⟩ := sel
  by_cases done : s.Finish p
  · exact .inl ⟨s,a,b,done⟩
  have disk := facing_disk D sph uniq g geo s t f
  exact .inr ⟨s,t,a,b,f,Strip.return_pair t disk ok e done⟩

/-- Keep the initial field, the intervening switches and the agreement
off the removed centres. The first three switches use only the six-hole.
Only the next five may use the additional five-hole. -/
theorem three_then_five (row : RimAt R h z) (six : (H).degree h = 6)
    (t : Axes.Two H z) (ok : Vertex.Proper (erase H (· = h)) p) :
    ∃ n q, n ≤ 3 ∧ Window.Travel (erase H (· = h)) p n q ∧
      Vertex.Proper (erase H (· = h)) q ∧
      ((∃ c, Vertex.Proper H c ∧ ∀ i, i ≠ h → c i = q i) ∨
       ∃ i, (H).degree (z i) = 5 ∧ Choice H h (z i) (z (i+3)) q ∧
         ((∃ s : Strip H 1, s.c 0 = z i ∧ s.c 1 = h ∧ s.Finish q) ∨
          Reversed R (z i) h q)) := by
  obtain ⟨n,q,b,path,valid,a⟩ := Axes.at_six geo.triangular row t
    (at_hub D sph uniq g row (by decide)) ok
  refine ⟨n,q,b,path,valid,?_⟩
  by_cases full : Moment.Full (q ∘ z)
  · rcases a with done|⟨i,five,pair⟩
    · exact .inl done
    exact .inr ⟨i,five,choice row valid full pair,
      play D sph uniq g geo (from_axis geo row six five valid pair)⟩
  exact .inl (Axes.fill row valid full)

end
end Sphere
end FourColor.Augment.Local.Straight
