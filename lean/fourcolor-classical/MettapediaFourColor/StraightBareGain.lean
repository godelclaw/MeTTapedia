import MettapediaFourColor.StraightCreditGain
import MettapediaFourColor.StraightBarePack
import MettapediaFourColor.StraightPolePentagonGain
import MettapediaFourColor.LocalPortFiveSubfamily
import MettapediaFourColor.StraightDiamondDisk

/-!
# Supplying a common exterior in the dual

A low erasure gives a usable starting field for every nonempty subset of
the selected pentagons. A single common orbit is retained throughout the
choice of repetitions. Different starting fields need not be connected.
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

variable (six : CubicDualInternallySixConnected G)
include g six

open BareRim Pentads

theorem exposure_needed (er : EraseLow H) (fail : ¬TaitColorable G) :
    180 + (LargeFaces H).card + 13 * tallExtras H + 2 * repeats H ≤
      13 * highFives H ∧ 16 ≤ highFives H ∧ 15 + tallExtras H ≤ highFives H ∧
      ∃ s, Pool H s := by
  have large : 12 ≤ (LargeFaces H).card := by
    by_contra! h
    exact fail (eleven_large_tait D sph g six er (by omega))
  let shared := unique_edges D sph g six.1
  have ok := geometry D sph shared g six
  have rules := strip_rules D sph g six (.inl er) fail
  have num := sixteen ok rules large
  exact ⟨BareRim.exposure ok rules,num.1,num.2,BareRim.pool ok rules large
    (pruned_of_failure D sph g six er fail)⟩

theorem exposure_gain {r : V → F2} {U : Finset V}
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)
    (low : highFives H < 16 ∨ highFives H < 15 + tallExtras H ∨
      13 * highFives H < 180 + (LargeFaces H).card + 13 * tallExtras H + 2 * repeats H) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  obtain ⟨a,b,c,_⟩ := exposure_needed D sph g six (erase_single D sph g all) fail
  omega

omit g six in
theorem pool_start (er : EraseLow H) {s t : Finset (Face D)} (b : Pool H s)
    (sub : t ⊆ s) (ne : t.Nonempty) :
    ∃ p, Vertex.Proper (Moment.erase H (· ∈ t)) p := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨deg,v,e,k⟩ := b.2.1 x (sub hx)
  obtain ⟨p,h⟩ := er k e.symm (by omega)
  exact ⟨p,fun _ _ r => h r.2.2 (fun eq => r.1 (eq.symm ▸ hx))
    (fun eq => r.2.1 (eq.symm ▸ hx))⟩


theorem pool_product {s u : Finset (Face D)} (b : Pool H s) (sub : u ⊆ s)
    {p} (ok : Vertex.Proper (Moment.erase H (· ∈ u)) p) :
    ∃ t q, Best H u p t q ∧
      (∀ a : Face D → Face D, (∀ x ∈ t, (H).Adj x (a x)) →
        ∃ z, Family (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) t z ∧
        (∀ x ∈ t, z x 0 = a x) ∧
        (let E := Moment.erase H (· ∈ t)
         let Z := slice E (Vertex.Route E q)
         5 ^ t.card * (hit Z z t).card = Z.card) ∧
        ∃ w, Vertex.Route (Moment.erase H (· ∈ u)) p w ∧
          Vertex.Route (Moment.erase H (· ∈ t)) q w ∧
          Vertex.Proper (Moment.erase H (· ∈ t)) w ∧ ∀ x ∈ t, w (z x 0) = w (z x 2)) ∧
      ∀ {n : ℕ}, 0 < n → ∀ {l : Fin (2 * n + 1) → Face D} {h},
        RimAt (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) h l →
        ¬alternate l ⊆ t := by
  have geo' := geometry D sph (unique_edges D sph g six.1) g six
  have atlas := basic_atlas D sph (unique_edges D sph g six.1) g geo'
  obtain ⟨t,q,h⟩ := Pentads.best ok
  have inc := h.sub.trans sub
  have deg : ∀ x ∈ t, (H).degree x = 5 := fun x hx => (b.2.1 x (inc hx)).1
  have sep : Separate H t := fun x hx y hy => b.1 x (inc hx) y (inc hy)
  refine ⟨t,q,h,?_,fun {_} hn {_} {_} a => h.no_alternate atlas deg sep hn a⟩
  intro a start
  obtain ⟨z,f,l⟩ := Pentads.family geo' deg sep a start
  exact ⟨z,f,l,h.fraction f atlas,h.choose f atlas⟩

end
end Sphere
end FourColor.Augment.Local.Straight
