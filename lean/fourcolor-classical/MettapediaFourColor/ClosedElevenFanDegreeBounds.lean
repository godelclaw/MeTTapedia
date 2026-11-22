import MettapediaFourColor.ClosedElevenFanNormalization
import MettapediaFourColor.ClosedElevenFanPentagons

/-!
# Upper and remote degree bounds of the normalized eleven-fan child

Exact normalized vertex labels identify every noncore vertex with one
retained source vertex. Triangular incidence counts bound its native
degree above by its source degree. A vertex remote from the contracted
core has no digonal incidence, so its original degree is unchanged.
-/
namespace FourColor.ClosedElevenFanDegreeBounds

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap
open ClosedElevenFanNative (P Model data triangular spherical)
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
  (N : Form rotation d cyclic arity tri five sphere low)

local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

theorem outside_label (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five sphere low degrees N) :
    ∃ w : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5,
      w ∉ K rotation d cyclic arity tri five sphere low ∧
        labels rotation d cyclic arity tri five sphere low degrees N v =
          q rotation d cyclic arity tri five sphere low w := by
  have different : labels rotation d cyclic arity tri five sphere low degrees N v ≠ none := by
    intro same
    apply away
    apply (labels rotation d cyclic arity tri five sphere low degrees N).injective
    exact same.trans (label_core rotation d cyclic arity tri five sphere low degrees N).symm
  cases value : labels rotation d cyclic arity tri five sphere low degrees N v with
  | none => exact (different value).elim
  | some w =>
    exact ⟨w.val,w.property,
      (SingleClusterQuotient.quotient_outside (K rotation d cyclic arity tri five sphere low)
        w.property).symm⟩

include degrees in
theorem balance (outer point : N.Dart)
    (w : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5)
    (away : w ∉ K rotation d cyclic arity tri five sphere low)
    (observed : q rotation d cyclic arity tri five sphere low (N.projection point).val.fst =
      q rotation d cyclic arity tri five sphere low w) :
    degree (native rotation d cyclic arity tri five sphere low N outer)
      ((native rotation d cyclic arity tri five sphere low N outer).vertOf point) +
      (SingleClusterFacialNormalization.digons
        (data rotation d cyclic arity tri five sphere low)
        (triangular rotation d cyclic arity tri five sphere low)
        (K rotation d cyclic arity tri five sphere low) w).card =
      (Model rotation d cyclic arity tri five sphere low).degree w :=
  SingleClusterFacialNormalization.degree_balance
    (data rotation d cyclic arity tri five sphere low)
    (triangular rotation d cyclic arity tri five sphere low)
    (spherical rotation d cyclic arity tri five sphere low)
    (K rotation d cyclic arity tri five sphere low) N
    (ClosedFanRetainedHatQuotient.cluster_connected (k := 4)
      (P rotation d cyclic arity tri five sphere low))
    (ClosedElevenFanNative.connected rotation d cyclic arity tri five sphere low degrees)
    (ClosedFanRetainedHatQuotient.crosses (k := 4)
      (P rotation d cyclic arity tri five sphere low)
      (ClosedElevenFanRecognition.injective rotation d cyclic arity tri five sphere low degrees))
    outer point w away observed

theorem upper (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five sphere low degrees N) :
    degree (native rotation d cyclic arity tri five sphere low N outer) v ≤ 6 := by
  obtain ⟨w,outside,value⟩ :=
    outside_label rotation d cyclic arity tri five sphere low degrees N v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five sphere low degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five sphere low degrees N
    outer point w outside observed
  change degree (native rotation d cyclic arity tri five sphere low N outer) ⟦point⟧ +
    (SingleClusterFacialNormalization.digons (data rotation d cyclic arity tri five sphere low)
      (triangular rotation d cyclic arity tri five sphere low)
      (K rotation d cyclic arity tri five sphere low) w).card =
    (Model rotation d cyclic arity tri five sphere low).degree w at account
  have profile := ClosedElevenFanPentagons.old_profile rotation d cyclic arity tri five sphere low
    degrees w outside
  rcases profile with first | second <;> omega

theorem remote (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five sphere low degrees N)
    (far : ¬ (rotationPrimalGraph (native rotation d cyclic arity tri five sphere low N outer)).Adj
      (core rotation d cyclic arity tri five sphere low degrees N) v) :
    5 ≤ degree (native rotation d cyclic arity tri five sphere low N outer) v := by
  obtain ⟨w,outside,value⟩ :=
    outside_label rotation d cyclic arity tri five sphere low degrees N v away
  have live : q rotation d cyclic arity tri five sphere low w ≠ none := by
    intro same
    exact outside ((SingleClusterQuotient.quotient_none
      (K rotation d cyclic arity tri five sphere low) w).mp same)
  have no_digons : SingleClusterFacialNormalization.digons
      (data rotation d cyclic arity tri five sphere low)
      (triangular rotation d cyclic arity tri five sphere low)
      (K rotation d cyclic arity tri five sphere low) w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    have property : (ClosedElevenFanNative.carrier rotation d cyclic arity tri five sphere low).face
        ((ClosedElevenFanNative.carrier rotation d cyclic arity tri five sphere low).face x) = x ∧
        q rotation d cyclic arity tri five sphere low x.val.fst =
          q rotation d cyclic arity tri five sphere low w := by
      simpa only [SingleClusterFacialNormalization.digons,Finset.mem_filter,
        Finset.mem_univ,true_and] using member
    obtain ⟨two,observed⟩ := property
    have source := SingleClusterQuotient.single (K rotation d cyclic arity tri five sphere low)
      live observed.symm
    have first := (SingleClusterFacialNormalization.digon_middle
      (data rotation d cyclic arity tri five sphere low)
      (triangular rotation d cyclic arity tri five sphere low)
      (K rotation d cyclic arity tri five sphere low) x
      (by rw [← source]; exact outside) two).1
    have hit : x.val.snd ∈ K rotation d cyclic arity tri five sphere low := by
      simpa only [QuotientDigonDeletion.original_face_source] using first
    have edge : (Model rotation d cyclic arity tri five sphere low).Adj w x.val.snd := by
      rw [source]
      exact x.val.adj
    have target : q rotation d cyclic arity tri five sphere low x.val.snd = none :=
      SingleClusterQuotient.quotient_inside (K rotation d cyclic arity tri five sphere low) hit
    have different : q rotation d cyclic arity tri five sphere low w ≠
        q rotation d cyclic arity tri five sphere low x.val.snd := by rwa [target]
    have mapped := SimpleGraph.map_adj_apply' edge different
    apply far
    apply (NativeNormalizedLabels.adjacency N.toForm
      (ClosedElevenFanNormalization.faithful rotation d cyclic arity tri five sphere low degrees)
      outer _ _).mpr
    change (Source rotation d cyclic arity tri five sphere low).Adj
      (labels rotation d cyclic arity tri five sphere low degrees N
        (core rotation d cyclic arity tri five sphere low degrees N))
      (labels rotation d cyclic arity tri five sphere low degrees N v)
    rw [label_core,value]
    change ((Model rotation d cyclic arity tri five sphere low).map
      (q rotation d cyclic arity tri five sphere low)).Adj none
      (q rotation d cyclic arity tri five sphere low w)
    simpa only [target] using mapped.symm
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five sphere low degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five sphere low degrees N
    outer point w outside observed
  rw [no_digons,Finset.card_empty,Nat.add_zero] at account
  change degree (native rotation d cyclic arity tri five sphere low N outer) ⟦point⟧ =
    (Model rotation d cyclic arity tri five sphere low).degree w at account
  have profile := ClosedElevenFanPentagons.old_profile rotation d cyclic arity tri five sphere low
    degrees w outside
  rcases profile with first | second <;> omega

end
end FourColor.ClosedElevenFanDegreeBounds
