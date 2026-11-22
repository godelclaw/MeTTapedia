import MettapediaFourColor.OddSingleSixDegreeBounds
import MettapediaFourColor.SingleOutsideNeighbourDegree

/-!
# The retained six-valent fan tip becomes degree two.

Its only exterior neighbour outside the contracted hats is the actual
extra vertex. The uniform triangular-incidence theorem supplies exact
native degree two and an actual low neighbour of the quotient core.
-/
namespace FourColor.OddSingleSixTipDegree

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap EulerianSphere
open GoertzelV24FaceDualConnectedness
open OddSingleSixNative (P H Model data triangular spherical)
open OddSingleSixNormalization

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

abbrev extra := OddSingleSixPorts.extraVertex rotation d cyclic arity tri five six sphere low

include degrees in
theorem extra_outside : (.inl (extra rotation d cyclic arity tri five six sphere low) :
    Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2)) ∉
      K rotation d cyclic arity tri five six sphere low := by
  rintro ⟨i,same⟩
  have equal := congrArg Subtype.val same
  rw [OddSingleSixPorts.hat_value] at equal
  exact SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low
    degrees _ equal

theorem only_outside
    (x : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2))
    (edge : (Model rotation d cyclic arity tri five six sphere low).Adj
      (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2)))) x)
    (outside : x ∉ K rotation d cyclic arity tri five six sphere low) :
    x = .inl (extra rotation d cyclic arity tri five six sphere low) := by
  cases x with
  | inr p => exact (outside True.intro).elim
  | inl v =>
    rcases OddSingleSixRecognition.tip_star rotation d cyclic arity tri five six sphere low
        v edge with first | last | middle
    · exact (outside ⟨0,first⟩).elim
    · exact (outside ⟨Fin.last (m + 2),last⟩).elim
    · exact congrArg Sum.inl middle

variable (N : Form rotation d cyclic arity tri five six sphere low)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

include degrees in
theorem two (outer point : N.Dart)
    (observed : q rotation d cyclic arity tri five six sphere low (N.projection point).val.fst =
      q rotation d cyclic arity tri five six sphere low
        (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2))))) :
    degree (native rotation d cyclic arity tri five six sphere low N outer)
      ((native rotation d cyclic arity tri five six sphere low N outer).vertOf point) = 2 := by
  exact SingleOutsideNeighbourDegree.degree_two
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (K rotation d cyclic arity tri five six sphere low)
    (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2))))
    (.inl (extra rotation d cyclic arity tri five six sphere low))
    (ClosedPairedFanQuotient.tip_outside (m := m + 2)
      (P rotation d cyclic arity tri five six sphere low)
      (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere low degrees))
    (extra_outside rotation d cyclic arity tri five six sphere low degrees)
    (OddSingleSixRecognition.extra_edge rotation d cyclic arity tri five six sphere low)
    (only_outside rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low) N
    (ClosedPairedFanQuotient.cluster_connected (m := m + 2) (by omega)
      (P rotation d cyclic arity tri five six sphere low))
    (OddSingleSixNative.connected rotation d cyclic arity tri five six sphere low degrees)
    (ClosedPairedFanQuotient.crosses (m := m + 2)
      (P rotation d cyclic arity tri five six sphere low)
      (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere low degrees))
    outer point observed

theorem low_neighbour (outer : N.Dart) : ∃ v,
    (rotationPrimalGraph (native rotation d cyclic arity tri five six sphere low N outer)).Adj
      (core rotation d cyclic arity tri five six sphere low degrees N) v ∧
    degree (native rotation d cyclic arity tri five six sphere low N outer) v ≤ 4 := by
  let w : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2) :=
    .inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2)))
  let L := labels rotation d cyclic arity tri five six sphere low degrees N
  let v := L.symm (q rotation d cyclic arity tri five six sphere low w)
  have value : L v = q rotation d cyclic arity tri five six sphere low w := L.apply_symm_apply _
  have outside : w ∉ K rotation d cyclic arity tri five six sphere low :=
    ClosedPairedFanQuotient.tip_outside (m := m + 2)
      (P rotation d cyclic arity tri five six sphere low)
      (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere low degrees)
  have live : q rotation d cyclic arity tri five six sphere low w ≠ none :=
    fun same => outside ((SingleClusterQuotient.quotient_none
      (K rotation d cyclic arity tri five six sphere low) w).mp same)
  refine ⟨v,?_,?_⟩
  · apply (NativeNormalizedLabels.adjacency N.toForm
      (OddSingleSixNormalization.faithful rotation d cyclic arity tri five six sphere low degrees)
      outer _ _).mpr
    change (Source rotation d cyclic arity tri five six sphere low).Adj
      (L (core rotation d cyclic arity tri five six sphere low degrees N)) (L v)
    rw [label_core,value]
    have edge : (Model rotation d cyclic arity tri five six sphere low).Adj w (.inr none) :=
      Or.inl rfl
    have hub : q rotation d cyclic arity tri five six sphere low (.inr none) = none :=
      SingleClusterQuotient.quotient_inside (K rotation d cyclic arity tri five six sphere low)
        True.intro
    have different : q rotation d cyclic arity tri five six sphere low w ≠
        q rotation d cyclic arity tri five six sphere low (.inr none) := by rwa [hub]
    have mapped := SimpleGraph.map_adj_apply' edge different
    change ((Model rotation d cyclic arity tri five six sphere low).map
      (q rotation d cyclic arity tri five six sphere low)).Adj none
      (q rotation d cyclic arity tri five six sphere low w)
    simpa only [hub] using mapped.symm
  · obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
    have observed : q rotation d cyclic arity tri five six sphere low (N.projection point).val.fst =
        q rotation d cyclic arity tri five six sphere low w := by
      exact (label_value rotation d cyclic arity tri five six sphere low degrees N
        outer point).symm.trans ((congrArg L atVertex).trans value)
    have exactDegree := two rotation d cyclic arity tri five six sphere low degrees N
      outer point observed
    change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ = 2
      at exactDegree
    rw [atVertex] at exactDegree
    omega

end
end FourColor.OddSingleSixTipDegree
