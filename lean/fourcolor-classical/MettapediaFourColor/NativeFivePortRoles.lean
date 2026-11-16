import MettapediaFourColor.NativeTenCycleRecognition
import MettapediaFourColor.FivePortLayerReflection

/-!
# The actual old cut ports supply a five-role ten-cycle placement

Every port is placed at its actual original vertex on the indexed facial
circuit. Matching of the cut makes these five indices distinct. Encoding
their set therefore supplies the five-in/five-out guard of the joint
layer theorem, with an exact interpretation of every role bit.
-/
namespace FourColor.NativeFivePortRoles

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj :=
  NativeTenCycleRecognition.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)

def point (i : Fin 10) : OrbitFace R :=
  (NativeCycleCoordinates.vertex boundary.walk ten i).val

theorem at_injective : Function.Injective (point rotation sphere degrees cut boundary ten) := by
  intro i j same
  exact NativeCycleCoordinates.injective boundary.walk ten boundary.cycle (Subtype.ext same)

theorem exists_index (p : BoundaryDart (D).toRotationSystem cut.side) :
    ∃ i : Fin 10,
      point rotation sphere degrees cut boundary ten i =
        p.val.val.fst := by
  obtain ⟨d,onWalk,based⟩ := boundary.ports p
  obtain ⟨i,same⟩ := NativeCycleCoordinates.covers boundary.walk ten d.fst
    (boundary.walk.dart_fst_mem_support_of_mem_darts onWalk)
  refine ⟨i,?_⟩
  change (NativeCycleCoordinates.vertex boundary.walk ten i).val = p.val.val.fst
  have actual : (NativeCycleCoordinates.vertex boundary.walk ten i).val = d.fst.val :=
    congrArg (fun f : {f // cut.side f} => f.val) same
  exact actual.trans based

def index (p : BoundaryDart (D).toRotationSystem cut.side) : Fin 10 :=
  (exists_index rotation sphere degrees cut boundary ten p).choose

theorem index_at (p : BoundaryDart (D).toRotationSystem cut.side) :
    point rotation sphere degrees cut boundary ten
      (index rotation sphere degrees cut boundary ten p) = p.val.val.fst :=
  (exists_index rotation sphere degrees cut boundary ten p).choose_spec

theorem index_injective : Function.Injective (index rotation sphere degrees cut boundary ten) := by
  intro p q same
  apply ExactFivePeeling.port_unique rotation sphere degrees cut
  exact (index_at rotation sphere degrees cut boundary ten p).symm.trans
    ((congrArg (point rotation sphere degrees cut boundary ten) same).trans
      (index_at rotation sphere degrees cut boundary ten q))

def roles : Finset (Fin 10) :=
  Finset.univ.image (index rotation sphere degrees cut boundary ten)

theorem roles_card : (roles rotation sphere degrees cut boundary ten).card = 5 := by
  rw [roles,Finset.card_image_of_injective _
    (index_injective rotation sphere degrees cut boundary ten),Finset.card_univ]
  simpa only [← Nat.card_eq_fintype_card] using
    NativeFiveShorePatch.port_count rotation sphere degrees cut

def mask : Fin 1024 := ⟨FivePortLayerReflection.encode
    (roles rotation sphere degrees cut boundary ten),
  (FivePortLayerReflection.encode_codec (roles rotation sphere degrees cut boundary ten)).1⟩

theorem five : FivePortLayerCode.count (mask rotation sphere degrees cut boundary ten).val = 5 :=
  (FivePortLayerReflection.encode_codec _).2.2.trans
    (roles_card rotation sphere degrees cut boundary ten)

theorem bit_iff (i : Fin 10) :
    (mask rotation sphere degrees cut boundary ten).val.testBit i.val = true ↔
      ∃ p : BoundaryDart (D).toRotationSystem cut.side,
        point rotation sphere degrees cut boundary ten i =
          p.val.val.fst := by
  change (FivePortLayerReflection.encode _).testBit i.val = true ↔ _
  rw [← FivePortLayerReflection.mem_decode,(FivePortLayerReflection.encode_codec _).2.1]
  constructor
  · intro member
    obtain ⟨p,_,same⟩ := Finset.mem_image.mp member
    exact ⟨p,same ▸ index_at rotation sphere degrees cut boundary ten p⟩
  · rintro ⟨p,same⟩
    have atIndex := index_at rotation sphere degrees cut boundary ten p
    have equal := at_injective rotation sphere degrees
      cut boundary ten (atIndex.trans same.symm)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,equal⟩

end
end FourColor.NativeFivePortRoles
