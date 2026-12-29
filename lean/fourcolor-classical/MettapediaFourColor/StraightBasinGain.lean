import MettapediaFourColor.LocalPortTurnFives
import MettapediaFourColor.StraightSeamGain
import MettapediaFourColor.StraightPoleOpenFive

/-!
# An opening supplied by regional curvature on an actual sphere

The region is generated from a single prescribed face. When fewer
than six pentagons lie beyond it and its neighbours, the outside
admits a greedy colouring. Any proper starting field on that outside
can then be carried to a field missing at most the prescribed face.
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


open Surround Port.Wheel Surround.EndCount
open BareRim Pentads
open Pentads.Curvature

include g in
theorem seven_cuts : SevenCuts R :=
  fun {_ _} rim => at_hub D sph uniq g rim (by decide)

variable (six : CubicDualInternallySixConnected G)
include g six

local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

theorem dual_euler : Curvature.Euler H := by
  unfold Curvature.Euler
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum]
  have e := dual_size D sph g six
  have same : Fintype.card (Face D) = Fintype.card (OrbitFace D.toRotationSystem) := rfl
  omega

theorem basin_restore (y : Face D) (p)
    (ok : Vertex.Proper (Moment.erase H (· ∈ basin B y)) p) : Arrives H (basin B y) p y := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  exact deliver (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) y p ok

theorem basin_remove {y} (ready : Ready B y) :
    ∃ p, Vertex.Proper (Moment.erase H (· = y)) p := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  exact ready.remove (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (Port.Height.Flood.connected D sph).preconnected
    (dual_euler D sph g six)

theorem basin_source {h y} (ready : Ready B y) (five : (H).degree y = 5) (e : (H).Adj h y) :
    (∃ p, Vertex.Proper H p) ∨ ∃ p, Defect H h y p := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  exact ready.source (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (Port.Height.Flood.connected D sph).preconnected
    (dual_euler D sph g six) five e

theorem basin_returns {h y} (ready : Ready B y) (five : (H).degree y = 5)
    {A : Finset (H).Dart} {S : Face D → Prop} (net : Triple.Returns B S A)
    (e : (H).Adj h y) (src : Triple.dart e ∈ A) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  obtain ⟨q,proper⟩ := ready.returns (basic_atlas D sph shared g a) (seven_cuts D sph shared g)
    (star_cuts D sph shared g a) (Port.Height.Flood.connected D sph).preconnected
    (dual_euler D sph g six) five net e src
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

theorem basin_erase (reached : ∀ ⦃a i⦄, 7 ≤ (H).degree a → (H).Adj a i →
    (H).degree i ≤ 6 → Ready B i) : EraseLow H := by
  intro a i high e low
  obtain ⟨p,ok⟩ := basin_remove D sph g six (reached high e low)
  exact ⟨p,fun _ _ h ax ay => ok ⟨ax,ay,h⟩⟩

theorem five_pair_bound (op : OpensFive H) (fail : ¬TaitColorable G) : ClusterBound H := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have bad (field : ∃ q, Vertex.Proper H q) : False := by
    obtain ⟨q,proper⟩ := field
    exact fail (Chamber.colour (D := D) (q := q) sph g
      (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))
  have guards : FiveChecks B :=
    ⟨covered_by_fives D sph g six (fun _ _ => op.wheel) fail,
      protected_by_fives D sph g six (fun _ _ _ => op.arc) fail,
      fun {_} d n f w e j hit =>
        bad (op.window a (multi_disks D sph shared g a) d n f w e j hit)⟩
  apply FiveChecks.cluster_bound a guards
  · intro test
    apply fail
    refine small_tait_from D sph shared g a ?_ test
    intro x z xz dx _
    obtain ⟨p,h⟩ := op xz.symm dx
    exact ⟨p,fun _ _ e => h e.2.2 (fun t => e.1 (.inr (t.symm ▸ xz)))
      (fun t => e.2.1 (.inr (t.symm ▸ xz))) (fun t => e.1 (.inl t))
      (fun t => e.2.1 (.inl t))⟩
  exact fun test => bad (DoubleFrom.field a (accept := (· = 5))
    (fun _ _ _ => op.arc) (arc_disks D sph shared g a) test)

theorem basin_cluster (ready : ∀ ⦃v x⦄, (H).Adj v x → (H).degree x = 5 → Ready B x ∨ Ready B v)
    {s : Finset _} (linked : ((H).induce (s : Set _)).Preconnected)
    (five : ∀ x ∈ s, (H).degree x = 5) (low : ∀ x ∈ s, ¬ SeesEight H x)
    (size : 5 ≤ s.card) : TaitColorable G := by
  have op : OpensFive H := by
    intro v x vx dx
    rcases ready vx dx with good|good
    · obtain ⟨p,h⟩ := basin_remove D sph g six good
      exact ⟨p,fun _ _ e _ _ ix jx => h ⟨ix,jx,e⟩⟩
    obtain ⟨p,h⟩ := basin_remove D sph g six good
    exact ⟨p,fun _ _ e iv jv _ _ => h ⟨iv,jv,e⟩⟩
  by_contra fail
  have := five_pair_bound D sph g six op fail s linked five low
  omega

theorem connected_cluster (conn : ((H).induce (Fives H : Set _)).Preconnected)
    {s : Finset _} (linked : ((H).induce (s : Set _)).Preconnected)
    (five : ∀ x ∈ s, (H).degree x = 5) (low : ∀ x ∈ s, ¬ SeesEight H x)
    (size : 5 ≤ s.card) : TaitColorable G :=
  basin_cluster D sph g six
    (fun _ _ _ d => .inl (five_ready (together_of_induce conn) d)) linked five low size

theorem fives_suffice (linked : ((H).induce (Fives H : Set _)).Preconnected)
    (low : ∀ p ∈ Fives H, ¬ SeesEight H p) : TaitColorable G := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  exact connected_cluster D sph g six linked linked (fun _ m => (Finset.mem_filter.mp m).2)
    low (le_trans (by decide : 5 ≤ 12) (fives_of_euler a (dual_euler D sph g six)))

theorem basin_gain (linked : ((H).induce (Fives H : Set _)).Preconnected)
    (low : ∀ p ∈ Fives H, ¬ SeesEight H p)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (fives_suffice D sph g six linked low)

end
end Sphere
end FourColor.Augment.Local.Straight
