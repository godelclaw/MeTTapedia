import MettapediaFourColor.FanSevenMinimalModel
import MettapediaFourColor.FanSevenGeometricRepair
import MettapediaFourColor.GraphRotationTransport
import MettapediaFourColor.ReferenceJointWheelExclusion

/-!
# The degree-seven fan in the actual reference induction domain

Native geometry supplies the entire fan graph and its interface. The
original rotation is pulled through that exact isomorphism. Its actual
smaller carrier has fewer original darts, so the reference's own minimality
supplies a complete colouring. The physical fan repair reconstructs one
whole native field, contradicting noncolourability. No minimality premise
on the relabelled graph or configuration certificate is used.
-/

namespace FourColor.ReferenceFanSevenExclusion

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ExceptionalOverlap ExceptionalCoreOrientation
open ReferenceEvenWheelExclusion (original native dualGraph)
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable
local instance {W : Type*} : DecidableEq W := Classical.typeDecidableEq W
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (M : Hypermap D) (minimal : M.MinimalCounterExample) (point : D)

local instance : Fintype (OrbitFace (original M minimal point).toRotationSystem) :=
  Fintype.ofFinite _

abbrev nativeRotation := ReferenceJointWheelExclusion.rotation M minimal point

variable (d : (dualGraph M minimal point).Dart)
  (degree : (dualGraph M minimal point).degree d.fst = 7)
  (five : ∀ i : Fin 4, (dualGraph M minimal point).degree
    (FanSevenMinimalModel.petal (original M minimal point) (native M minimal point) d
      (FanSevenNativePorts.inner i)) = 5)

abbrev Exterior := FanSevenMinimalModel.Exterior
  (original M minimal point) (native M minimal point) d
abbrev exterior := FanSevenMinimalModel.exterior
  (original M minimal point) (native M minimal point) d
abbrev ports := FanSevenMinimalModel.ports
  (original M minimal point) (native M minimal point) d degree
abbrev Model := FanSevenMinimalModel.Model
  (original M minimal point) (native M minimal point) d degree
abbrev modelIso := FanSevenMinimalModel.iso
  (original M minimal point) (native M minimal point) d degree five

def rotation : Data (Model M minimal point d degree) :=
  GraphRotationTransport.pull (modelIso M minimal point d degree five)
    (nativeRotation M minimal point)

theorem triangular : Triangular (rotation M minimal point d degree five) :=
  GraphRotationTransport.triangular (modelIso M minimal point d degree five)
    (nativeRotation M minimal point)
    (MinimalExceptionalEmbedding.triangular (original M minimal point) (native M minimal point))

theorem sphere : SphericalSixStarSupply.Sphere (Model M minimal point d degree)
    (rotation M minimal point d degree five) :=
  GraphRotationTransport.sphere (modelIso M minimal point d degree five)
    (nativeRotation M minimal point)
    (MinimalExceptionalEmbedding.triangular (original M minimal point) (native M minimal point))
    (ReferenceJointWheelExclusion.sphere M minimal point)

theorem planar :
    (SimpleGraphBridge.rotationHypermap (rotation M minimal point d degree five)).Planar :=
  GraphRotationTransport.planar_of_sphere (rotation M minimal point d degree five)
    (triangular M minimal point d degree five) (sphere M minimal point d degree five)

theorem middle : FanSevenExteriorConnected.MiddleFacial (ports M minimal point d degree)
    (rotation M minimal point d degree five) := by
  apply FanSevenExteriorConnected.middle_of_facial
  intro a b c ab bc ca
  let E := modelIso M minimal point d degree five
  rcases MinimalExceptionalEmbedding.triangle_facial (original M minimal point)
      (native M minimal point) (E.map_adj_iff.mpr ab)
      (E.map_adj_iff.mpr bc) (E.map_adj_iff.mpr ca) with first | second
  · exact Or.inl (GraphRotationTransport.corner E (nativeRotation M minimal point) first)
  · exact Or.inr (GraphRotationTransport.corner E (nativeRotation M minimal point) second)

theorem rim_image (i : Fin 7) : modelIso M minimal point d degree five
    (rim (ports M minimal point d degree) i) =
      FanSevenMinimalModel.petal (original M minimal point) (native M minimal point) d i := by
  fin_cases i <;> rfl

theorem hub_turns (i j : Fin 7) (next : i.val + 1 = j.val) :
    (rotation M minimal point d degree five).toRotationSystem.phi
      ⟨(rim (ports M minimal point d degree) i,.inr none),
        (hub_adjacent (ports M minimal point d degree) i).symm⟩ =
      ⟨(.inr none,rim (ports M minimal point d degree) j),
        hub_adjacent (ports M minimal point d degree) j⟩ := by
  let E := modelIso M minimal point d degree five
  have after : i+1 = j := by
    apply Fin.ext
    have bound := j.isLt
    simpa only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega : i.val+1 < 7)] using next
  have native_corner : Corner (nativeRotation M minimal point)
      (E (.inr none)) (E (rim (ports M minimal point d degree) i))
      (E (rim (ports M minimal point d degree) j)) := by
    rw [rim_image,rim_image]
    change Corner (nativeRotation M minimal point) d.fst
      (EvenWheelBoundaryReading.petal (nativeRotation M minimal point) d i)
      (EvenWheelBoundaryReading.petal (nativeRotation M minimal point) d j)
    rw [← after]
    exact EvenWheelBoundaryReading.hub_corner (nativeRotation M minimal point) d
      (MinimalExceptionalEmbedding.cyclic (original M minimal point) (native M minimal point))
      degree i
  exact (GraphRotationTransport.corner E (nativeRotation M minimal point) native_corner).2.2

abbrev KeptDart := FanSevenCarrierRepair.Dart
  (H := exterior M minimal point d) (ports M minimal point d degree)
abbrev carrier := FanSevenCarrierRepair.carrier (ports M minimal point d degree)
  (rotation M minimal point d degree five) (triangular M minimal point d degree five)

theorem smaller :
    Hypermap.PlanarBridgelessPlainPrecubic (carrier M minimal point d degree five).dual ∧
    Nat.card (KeptDart M minimal point d degree) < Nat.card D := by
  have result := FanSevenGeometricRepair.smaller (ports M minimal point d degree)
    (FanSevenMinimalModel.port_injective
      (original M minimal point) (native M minimal point) d degree)
    (FanSevenMinimalModel.independent (original M minimal point) (native M minimal point) d degree)
    (rotation M minimal point d degree five) (triangular M minimal point d degree five)
    (sphere M minimal point d degree five) (middle M minimal point d degree five)
    (FanSevenMinimalModel.edges (original M minimal point) (native M minimal point) d degree five)
  have count : Nat.card (Model M minimal point d degree).Dart = Nat.card D :=
    (Nat.card_congr (GraphRotationTransport.darts (modelIso M minimal point d degree five))).trans
      (ReferenceEvenWheelExclusion.dart_count M minimal point)
  exact ⟨result.1,result.2.trans_eq count⟩

theorem reconstruct (k : KeptDart M minimal point d degree → Color)
    (proper : (carrier M minimal point d degree five).GraphColoring k) :
    ∃ C : (FanSevenQuotient.source (H := exterior M minimal point d)
        (ports M minimal point d degree)).Coloring Color,
      ∃ E : (exterior M minimal point d).Coloring Color,
      ∃ h : History (FanSevenQuotient.exteriorColor (ports M minimal point d degree)
        (FanSevenMinimalModel.independent
          (original M minimal point) (native M minimal point) d degree) C) E,
      h.length ≤ 6 ∧ (∀ e : KeptDart M minimal point d degree,
        C (FanSevenQuotient.quotient (ports M minimal point d degree) e.val.fst) = k e) ∧
      ∃ F : (dualGraph M minimal point).Coloring Color,
        ∀ v : Exterior M minimal point d, F v.val = E v := by
  obtain ⟨C,E,h,len,read,F,same⟩ := FanSevenGeometricRepair.reconstruct
    (ports M minimal point d degree)
    (FanSevenMinimalModel.port_injective
      (original M minimal point) (native M minimal point) d degree)
    (FanSevenMinimalModel.independent (original M minimal point) (native M minimal point) d degree)
    (rotation M minimal point d degree five) (triangular M minimal point d degree five)
    (sphere M minimal point d degree five) (middle M minimal point d degree five)
    (planar M minimal point d degree five) (hub_turns M minimal point d degree five)
    (FanSevenMinimalModel.edges (original M minimal point) (native M minimal point) d degree five)
    k proper
  let e := modelIso M minimal point d degree five
  refine ⟨C,E,h,len,read,F.comp e.symm.toHom,?_⟩
  intro v
  have old : e.symm v.val = .inl v := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  change F (e.symm v.val) = E v
  rw [old]
  exact same v

include M minimal point d degree five in
/-- Original reference minimality colours the actual smaller map. The
shared reconstructed native field contradicts its noncolourability. -/
theorem exclude : False := by
  obtain ⟨admissible,strict⟩ := smaller M minimal point d degree five
  obtain ⟨k,proper⟩ := minimal.minimal
    (carrier M minimal point d degree five).dual admissible strict
  obtain ⟨C,E,h,len,read,F,same⟩ := reconstruct M minimal point d degree five k
    ((Hypermap.coloring_dual_iff k).mp proper)
  apply ActualDualContract.not_colorable (original M minimal point) (native M minimal point)
  refine ⟨fun d => F d.fst,?_,?_⟩
  · intro d same
    exact F.valid d.adj same.symm
  · intro d
    exact congrArg F ((nativeRotation M minimal point).vertexRotation_fst d)

end
end FourColor.ReferenceFanSevenExclusion
