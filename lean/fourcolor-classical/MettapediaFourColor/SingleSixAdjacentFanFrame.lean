import MettapediaFourColor.SingleSixAdjacentFanNormalization
import MettapediaFourColor.AdjacentTipFanDigons
import MettapediaFourColor.NativeQuotientSimpleCore

/-!
# The adjacent-tip child preserves the native geometric frame

Complete quotient labels identify every noncore child vertex with its
unique original exterior vertex. Native degree plus lost digonal
incidences equals original degree. Thus noncore degrees are at most six,
remote vertices retain their original degree, and off-core parallel
edges are excluded by the simple original graph.
-/
namespace FourColor.SingleSixAdjacentFanFrame

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap ReferenceRotationRealization
open SingleSixAdjacentFanNormalization (operation K q Source carrier Form native)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (N : Form rotation d cyclic arity tri five six sphere minimum degrees)

local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "O" => operation rotation d cyclic arity tri five six sphere minimum degrees
local notation "cluster" => K rotation d cyclic arity tri five six sphere minimum degrees
local notation "Q" => q rotation d cyclic arity tri five six sphere minimum degrees
local notation "faithful" => And.right (SingleSixAdjacentFanNormalization.planar_and_faithful
  rotation d cyclic arity tri five six sphere minimum degrees)

def labels := NativeNormalizedLabels.vertices N.toForm faithful
def core := (labels rotation d cyclic arity tri five six sphere minimum degrees N).symm none

theorem label_core : labels rotation d cyclic arity tri five six sphere minimum degrees N
    (core rotation d cyclic arity tri five six sphere minimum degrees N) = none :=
  Equiv.apply_symm_apply _ _

theorem label_value (outer point : N.Dart) :
    labels rotation d cyclic arity tri five six sphere minimum degrees N
      ((native rotation d cyclic arity tri five six sphere minimum degrees N outer).vertOf point) =
        Q (N.projection point).val.fst := rfl

theorem outside_label (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere minimum degrees N) :
    ∃ w : V, w ∉ cluster ∧
      labels rotation d cyclic arity tri five six sphere minimum degrees N v = Q w := by
  have different : labels rotation d cyclic arity tri five six sphere minimum degrees N v ≠
      none := by
    intro same
    apply away
    apply (labels rotation d cyclic arity tri five six sphere minimum degrees N).injective
    exact same.trans (label_core rotation d cyclic arity tri five six sphere minimum degrees N).symm
  cases value : labels rotation d cyclic arity tri five six sphere minimum degrees N v with
  | none => exact (different value).elim
  | some w =>
    exact ⟨w.val,w.property,(SingleClusterQuotient.quotient_outside cluster w.property).symm⟩

theorem balance (outer point : N.Dart) (w : V) (outside : w ∉ cluster)
    (observed : Q (N.projection point).val.fst = Q w) :
    degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
      ((native rotation d cyclic arity tri five six sphere minimum degrees N outer).vertOf point) +
        (SingleClusterFacialNormalization.digons rotation tri cluster w).card = G.degree w :=
  SingleClusterFacialNormalization.degree_balance rotation tri sphere cluster N (O).connected
    (SingleSixAdjacentFanConnected.connected rotation d cyclic arity tri
      five six sphere minimum degrees)
    ⟨(O).hub,(O).hub_inside,(O).start,(O).start_outside,((O).hub_adj _).mpr (Or.inl rfl)⟩
    outer point w outside observed

theorem upper (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere minimum degrees N) :
    degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer) v ≤ 6 := by
  obtain ⟨w,outside,value⟩ := outside_label rotation d cyclic arity tri
    five six sphere minimum degrees N v away
  have notHub : w ≠ d.fst := by intro same; subst w; exact outside (O).hub_inside
  have profile := degrees w notHub
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five six sphere minimum degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five six sphere minimum degrees N
    outer point w outside observed
  change degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
    ⟦point⟧ + (SingleClusterFacialNormalization.digons rotation tri cluster w).card = G.degree w
    at account
  rcases profile with first | second <;> omega

theorem remote (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere minimum degrees N)
    (far : ¬ (rotationPrimalGraph
      (native rotation d cyclic arity tri five six sphere minimum degrees N outer)).Adj
        (core rotation d cyclic arity tri five six sphere minimum degrees N) v) :
    5 ≤ degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer) v := by
  obtain ⟨w,outside,value⟩ := outside_label rotation d cyclic arity tri
    five six sphere minimum degrees N v away
  have live : Q w ≠ none :=
    fun same => outside ((SingleClusterQuotient.quotient_none cluster w).mp same)
  have originalRemote (a : V) (inside : a ∈ cluster) : ¬ G.Adj a w := by
    intro edge
    have atCore : Q a = none := SingleClusterQuotient.quotient_inside cluster inside
    have distinct : Q a ≠ Q w := by rw [atCore]; exact live.symm
    have mapped := SimpleGraph.map_adj_apply' (f := Q) edge distinct
    apply far
    apply (NativeNormalizedLabels.adjacency N.toForm faithful outer _ _).mpr
    change (Source rotation d cyclic arity tri five six sphere minimum degrees).Adj
      (labels rotation d cyclic arity tri five six sphere minimum degrees N
        (core rotation d cyclic arity tri five six sphere minimum degrees N))
      (labels rotation d cyclic arity tri five six sphere minimum degrees N v)
    rw [label_core,value]
    change (G.map Q).Adj none (Q w)
    simpa only [atCore] using mapped
  have noDigons :=
    AdjacentTipFanDigons.no_digons_of_remote (O) rotation tri w outside originalRemote
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have observed := (label_value rotation d cyclic arity tri five six sphere minimum degrees N
    outer point).symm.trans value
  have account := balance rotation d cyclic arity tri five six sphere minimum degrees N
    outer point w outside observed
  rw [noDigons,Finset.card_empty,Nat.add_zero] at account
  change degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
    ⟦point⟧ = G.degree w at account
  rw [account]
  exact minimum w

theorem away (outer : N.Dart) :
    NativeSimpleCore.Away
      (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
      (core rotation d cyclic arity tri five six sphere minimum degrees N) := by
  have atHub : Q d.fst = none := (O).quotient_inside (O).hub_inside
  have single : CoreRemoteQuotient.SingleCore Q d.fst := by
    intro u v same
    rcases (SingleClusterQuotient.quotient_eq cluster).mp same with equal | inside
    · exact Or.inl equal
    · exact Or.inr ((SingleClusterQuotient.quotient_inside cluster inside.1).trans atHub.symm)
  apply NativeQuotientSimpleCore.supplied
    (native rotation d cyclic arity tri five six sphere minimum degrees N outer) G Q d.fst
    (labels rotation d cyclic arity tri five six sphere minimum degrees N)
    (core rotation d cyclic arity tri five six sphere minimum degrees N) single
    (labels rotation d cyclic arity tri five six sphere minimum degrees N).injective
    ((label_core rotation d cyclic arity tri five six sphere minimum degrees N).trans atHub.symm)
    (fun point => (N.projection point).val)
  · intro a b same
    exact N.injective (Subtype.ext same)
  · intro point
    exact label_value rotation d cyclic arity tri five six sphere minimum degrees N outer point
  · intro point
    change Q (N.projection (N.map.edge point)).val.fst = Q (N.projection point).val.snd
    rw [N.edge_preserved]
    rfl

end
end FourColor.SingleSixAdjacentFanFrame
