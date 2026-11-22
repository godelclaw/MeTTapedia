import MettapediaFourColor.ClosedElevenFanOddBudget

/-!
# The retained tip supplies a low neighbour of the normalized core

One actual hub--tip--petal face loses its internal hub--petal edge.
Its exterior tip incidence is therefore digonal before normalization.
Degree balance lowers the original five-valent tip to at most four;
the complete quotient adjacency retains its edge to the core.
-/
namespace FourColor.ClosedElevenFanLowVertex

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap ExceptionalCoreOrientation
open ClosedElevenFanNative (P Model E data triangular)
open ClosedElevenFanNormalization (K q Source Form native labels core label_value label_core)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, G.degree (PuncturedStarReturns.rim rotation d (n := 6) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

theorem tip_corner : Corner (data rotation d cyclic arity tri five sphere low)
    (.inr (some (0,false))) (.inr none)
    (.inl (P rotation d cyclic arity tri five sphere low (tip (m := 5)))) := by
  apply GraphRotationTransport.corner (E rotation d cyclic arity tri five sphere low) rotation
  exact Corner.rotate rotation tri (Corner.rotate rotation tri
    (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity (0 : Fin 11)))

include degrees in
theorem tip_digons : 0 < (SingleClusterFacialNormalization.digons
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (K rotation d cyclic arity tri five sphere low)
    (.inl (P rotation d cyclic arity tri five sphere low (tip (m := 5))))).card :=
  SingleClusterFacialNormalization.digons_positive
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (K rotation d cyclic arity tri five sphere low)
    (tip_corner rotation d cyclic arity tri five sphere low) True.intro True.intro
    (ClosedFanRetainedHatQuotient.tip_outside (k := 4)
      (P rotation d cyclic arity tri five sphere low)
      (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees))

variable (N : Form rotation d cyclic arity tri five sphere low)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

theorem low_neighbour (outer : N.Dart) : ∃ v,
    (rotationPrimalGraph (native rotation d cyclic arity tri five sphere low N outer)).Adj
      (core rotation d cyclic arity tri five sphere low degrees N) v ∧
    degree (native rotation d cyclic arity tri five sphere low N outer) v ≤ 4 := by
  let w : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5 :=
    .inl (P rotation d cyclic arity tri five sphere low (tip (m := 5)))
  let L := labels rotation d cyclic arity tri five sphere low degrees N
  let v := L.symm (q rotation d cyclic arity tri five sphere low w)
  have value : L v = q rotation d cyclic arity tri five sphere low w := L.apply_symm_apply _
  have outside : w ∉ K rotation d cyclic arity tri five sphere low :=
    ClosedFanRetainedHatQuotient.tip_outside (k := 4)
      (P rotation d cyclic arity tri five sphere low)
      (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees)
  have live : q rotation d cyclic arity tri five sphere low w ≠ none :=
    fun same => outside ((SingleClusterQuotient.quotient_none
      (K rotation d cyclic arity tri five sphere low) w).mp same)
  refine ⟨v,?_,?_⟩
  · apply (NativeNormalizedLabels.adjacency N.toForm
      (ClosedElevenFanNormalization.faithful rotation d cyclic arity tri five sphere low degrees)
      outer _ _).mpr
    change (Source rotation d cyclic arity tri five sphere low).Adj
      (L (core rotation d cyclic arity tri five sphere low degrees N)) (L v)
    rw [label_core,value]
    have edge : (Model rotation d cyclic arity tri five sphere low).Adj w (.inr none) :=
      Or.inl rfl
    have hub : q rotation d cyclic arity tri five sphere low (.inr none) = none :=
      SingleClusterQuotient.quotient_inside (K rotation d cyclic arity tri five sphere low)
        True.intro
    have different : q rotation d cyclic arity tri five sphere low w ≠
        q rotation d cyclic arity tri five sphere low (.inr none) := by rwa [hub]
    have mapped := SimpleGraph.map_adj_apply' edge different
    change ((Model rotation d cyclic arity tri five sphere low).map
      (q rotation d cyclic arity tri five sphere low)).Adj none
      (q rotation d cyclic arity tri five sphere low w)
    simpa only [hub] using mapped.symm
  · obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
    have observed : q rotation d cyclic arity tri five sphere low (N.projection point).val.fst =
        q rotation d cyclic arity tri five sphere low w := by
      exact (label_value rotation d cyclic arity tri five sphere low degrees N
        outer point).symm.trans ((congrArg L atVertex).trans value)
    have balance := ClosedElevenFanDegreeBounds.balance rotation d cyclic arity tri five sphere low
      degrees N outer point w outside observed
    change degree (native rotation d cyclic arity tri five sphere low N outer) ⟦point⟧ +
      (SingleClusterFacialNormalization.digons (data rotation d cyclic arity tri five sphere low)
        (triangular rotation d cyclic arity tri five sphere low)
        (K rotation d cyclic arity tri five sphere low) w).card =
      (Model rotation d cyclic arity tri five sphere low).degree w at balance
    have oldDegree : (Model rotation d cyclic arity tri five sphere low).degree w = 5 :=
      ClosedElevenFanPentagons.tip_degree rotation d cyclic arity tri five sphere low
    rw [atVertex,oldDegree] at balance
    have lost := tip_digons rotation d cyclic arity tri five sphere low degrees
    change 0 < (SingleClusterFacialNormalization.digons
      (data rotation d cyclic arity tri five sphere low)
      (triangular rotation d cyclic arity tri five sphere low)
      (K rotation d cyclic arity tri five sphere low) w).card at lost
    omega

end
end FourColor.ClosedElevenFanLowVertex
