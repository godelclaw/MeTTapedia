import MettapediaFourColor.OddSingleSixNormalization
import MettapediaFourColor.NativeQuotientSimpleCore
import MettapediaFourColor.OddSingleSixPentagons

/-!
# Actual normalized off-core degrees at every odd fan width.

Complete quotient labels identify each noncore native vertex with its
unique original exterior vertex. Native degree plus lost digons equals
its source degree; remote vertices lose no incidences.
-/
namespace FourColor.OddSingleSixDegreeBounds

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap
open OddSingleSixNative (P Model data triangular spherical)
open OddSingleSixNormalization (K q Source Form native labels core label_value label_core)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (N : Form rotation d cyclic arity tri five six sphere low)

local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

theorem outside_label (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere low degrees N) :
    ∃ w : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2),
      w ∉ K rotation d cyclic arity tri five six sphere low ∧
        labels rotation d cyclic arity tri five six sphere low degrees N v =
          q rotation d cyclic arity tri five six sphere low w := by
  have different : labels rotation d cyclic arity tri five six sphere low degrees N v ≠ none := by
    intro same
    apply away
    apply (labels rotation d cyclic arity tri five six sphere low degrees N).injective
    exact same.trans (label_core rotation d cyclic arity tri five six sphere low degrees N).symm
  cases value : labels rotation d cyclic arity tri five six sphere low degrees N v with
  | none => exact (different value).elim
  | some w =>
    exact ⟨w.val,w.property,
      (SingleClusterQuotient.quotient_outside (K rotation d cyclic arity tri five six sphere low)
        w.property).symm⟩

include degrees in
theorem balance (outer point : N.Dart)
    (w : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2))
    (away : w ∉ K rotation d cyclic arity tri five six sphere low)
    (observed : q rotation d cyclic arity tri five six sphere low (N.projection point).val.fst =
      q rotation d cyclic arity tri five six sphere low w) :
    degree (native rotation d cyclic arity tri five six sphere low N outer)
      ((native rotation d cyclic arity tri five six sphere low N outer).vertOf point) +
      (SingleClusterFacialNormalization.digons
        (data rotation d cyclic arity tri five six sphere low)
        (triangular rotation d cyclic arity tri five six sphere low)
        (K rotation d cyclic arity tri five six sphere low) w).card =
      (Model rotation d cyclic arity tri five six sphere low).degree w :=
  SingleClusterFacialNormalization.degree_balance
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low)
    (K rotation d cyclic arity tri five six sphere low) N
    (ClosedPairedFanQuotient.cluster_connected (m := m + 2) (by omega)
      (P rotation d cyclic arity tri five six sphere low))
    (OddSingleSixNative.connected rotation d cyclic arity tri five six sphere low degrees)
    (ClosedPairedFanQuotient.crosses (m := m + 2)
      (P rotation d cyclic arity tri five six sphere low)
      (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere low degrees))
    outer point w away observed

theorem upper (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere low degrees N) :
    degree (native rotation d cyclic arity tri five six sphere low N outer) v ≤ 6 := by
  obtain ⟨w,outside,value⟩ :=
    outside_label rotation d cyclic arity tri five six sphere low degrees N v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five six sphere low degrees N
    outer point w outside observed
  change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ +
    (SingleClusterFacialNormalization.digons (data rotation d cyclic arity tri five six sphere low)
      (triangular rotation d cyclic arity tri five six sphere low)
      (K rotation d cyclic arity tri five six sphere low) w).card =
    (Model rotation d cyclic arity tri five six sphere low).degree w at account
  have profile := OddSingleSixPentagons.old_profile rotation d cyclic arity tri five six sphere low
    degrees w outside
  rcases profile with first | second <;> omega

theorem remote (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere low degrees N)
    (far : ¬ (rotationPrimalGraph
      (native rotation d cyclic arity tri five six sphere low N outer)).Adj
      (core rotation d cyclic arity tri five six sphere low degrees N) v) :
    5 ≤ degree (native rotation d cyclic arity tri five six sphere low N outer) v := by
  obtain ⟨w,outside,value⟩ :=
    outside_label rotation d cyclic arity tri five six sphere low degrees N v away
  have live : q rotation d cyclic arity tri five six sphere low w ≠ none := by
    intro same
    exact outside ((SingleClusterQuotient.quotient_none
      (K rotation d cyclic arity tri five six sphere low) w).mp same)
  have no_digons : SingleClusterFacialNormalization.digons
      (data rotation d cyclic arity tri five six sphere low)
      (triangular rotation d cyclic arity tri five six sphere low)
      (K rotation d cyclic arity tri five six sphere low) w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    have property :
        (OddSingleSixNative.carrier rotation d cyclic arity tri five six sphere low).face
        ((OddSingleSixNative.carrier rotation d cyclic arity tri five six sphere low).face x) = x ∧
        q rotation d cyclic arity tri five six sphere low x.val.fst =
          q rotation d cyclic arity tri five six sphere low w := by
      simpa only [SingleClusterFacialNormalization.digons,Finset.mem_filter,
        Finset.mem_univ,true_and] using member
    obtain ⟨two,observed⟩ := property
    have source := SingleClusterQuotient.single (K rotation d cyclic arity tri five six sphere low)
      live observed.symm
    have first := (SingleClusterFacialNormalization.digon_middle
      (data rotation d cyclic arity tri five six sphere low)
      (triangular rotation d cyclic arity tri five six sphere low)
      (K rotation d cyclic arity tri five six sphere low) x
      (by rw [← source]; exact outside) two).1
    have hit : x.val.snd ∈ K rotation d cyclic arity tri five six sphere low := by
      simpa only [QuotientDigonDeletion.original_face_source] using first
    have edge : (Model rotation d cyclic arity tri five six sphere low).Adj w x.val.snd := by
      rw [source]
      exact x.val.adj
    have target : q rotation d cyclic arity tri five six sphere low x.val.snd = none :=
      SingleClusterQuotient.quotient_inside (K rotation d cyclic arity tri five six sphere low) hit
    have different : q rotation d cyclic arity tri five six sphere low w ≠
        q rotation d cyclic arity tri five six sphere low x.val.snd := by rwa [target]
    have mapped := SimpleGraph.map_adj_apply' edge different
    apply far
    apply (NativeNormalizedLabels.adjacency N.toForm
      (OddSingleSixNormalization.faithful rotation d cyclic arity tri five six sphere low degrees)
      outer _ _).mpr
    change (Source rotation d cyclic arity tri five six sphere low).Adj
      (labels rotation d cyclic arity tri five six sphere low degrees N
        (core rotation d cyclic arity tri five six sphere low degrees N))
      (labels rotation d cyclic arity tri five six sphere low degrees N v)
    rw [label_core,value]
    change ((Model rotation d cyclic arity tri five six sphere low).map
      (q rotation d cyclic arity tri five six sphere low)).Adj none
      (q rotation d cyclic arity tri five six sphere low w)
    simpa only [target] using mapped.symm
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five six sphere low degrees N
    outer point w outside observed
  rw [no_digons,Finset.card_empty,Nat.add_zero] at account
  change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ =
    (Model rotation d cyclic arity tri five six sphere low).degree w at account
  have profile := OddSingleSixPentagons.old_profile rotation d cyclic arity tri five six sphere low
    degrees w outside
  rcases profile with first | second <;> omega

theorem away (outer : N.Dart) :
    NativeSimpleCore.Away (native rotation d cyclic arity tri five six sphere low N outer)
      (core rotation d cyclic arity tri five six sphere low degrees N) := by
  let K := OddSingleSixNormalization.K rotation d cyclic arity tri five six sphere low
  let Q := q rotation d cyclic arity tri five six sphere low
  let M := Model rotation d cyclic arity tri five six sphere low
  let L := labels rotation d cyclic arity tri five six sphere low degrees N
  let hub : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2) := .inr none
  have atHub : Q hub = none := SingleClusterQuotient.quotient_inside K True.intro
  have single : CoreRemoteQuotient.SingleCore Q hub := by
    intro u v same
    rcases (SingleClusterQuotient.quotient_eq K).mp same with equal | inside
    · exact Or.inl equal
    · exact Or.inr ((SingleClusterQuotient.quotient_inside K inside.1).trans atHub.symm)
  apply NativeQuotientSimpleCore.supplied
    (native rotation d cyclic arity tri five six sphere low N outer) M Q hub L
    (core rotation d cyclic arity tri five six sphere low degrees N) single L.injective
    ((label_core rotation d cyclic arity tri five six sphere low degrees N).trans atHub.symm)
    (fun point => (N.projection point).val)
  · intro a b same
    exact N.injective (Subtype.ext same)
  · intro point
    exact label_value rotation d cyclic arity tri five six sphere low degrees N outer point
  · intro point
    change Q (N.projection (N.map.edge point)).val.fst = Q (N.projection point).val.snd
    rw [N.edge_preserved]
    rfl

end
end FourColor.OddSingleSixDegreeBounds
