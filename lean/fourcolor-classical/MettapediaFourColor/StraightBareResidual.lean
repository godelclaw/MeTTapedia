import MettapediaFourColor.StraightCreditResidual
import MettapediaFourColor.StraightBareGain

/-!
# A necessary set of geometric contacts and its joint test

Any counterexample supplies at least five independent pentagons touching
large vertices. On every nonempty subset we can start, and in every
starting class we can minimise the number of unfilled holes. Every
assignment of a diagonal to each remaining hole must be realisable at
once, even keeping all other vertices properly coloured.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
open Port.Wheel.Parallel.Junction

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround Port.Wheel

open Opposite EvenWheelBoundaryReading

open BareRim Pentads

def Trials {W : Type} [Fintype W] [DecidableEq W] {K : SimpleGraph W} (S : Data K)
    (s : Finset W) :=
  ∀ u ⊆ s, u.Nonempty →
    (∃ p, Vertex.Proper (Moment.erase K (· ∈ u)) p) ∧
    ∀ p, Vertex.Proper (Moment.erase K (· ∈ u)) p →
    ∃ t q, t.Nonempty ∧ Best K u p t q ∧
      (∀ a : W → W, (∀ x ∈ t, K.Adj x (a x)) →
        ∃ z, Family S t z ∧ (∀ x ∈ t, z x 0 = a x) ∧
        (let E := Moment.erase K (· ∈ t)
         let Z := slice E (Vertex.Route E q)
         5 ^ t.card * (hit Z z t).card = Z.card) ∧
        ∃ w, Vertex.Route (Moment.erase K (· ∈ u)) p w ∧
          Vertex.Route (Moment.erase K (· ∈ t)) q w ∧
          Vertex.Proper (Moment.erase K (· ∈ t)) w ∧ ∀ x ∈ t, w (z x 0) = w (z x 2)) ∧
      ∀ {n : ℕ}, 0 < n → ∀ {l : Fin (2 * n + 1) → W} {h},
        RimAt S h l → ¬alternate l ⊆ t

theorem persist_of_exposure
    (solve : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       180 + (LargeFaces K).card + 13 * tallExtras K + 2 * repeats K ≤ 13 * highFives K ∧
       16 ≤ highFives K ∧ 15 + tallExtras K ≤ highFives K ∧
       ∃ s, Pool K s ∧ Trials S s) →
      12 ≤ (LargeFaces (dual D sph)).card →
      684 ≤ Pay.Credit.capacity (dual D sph) (LargeFaces (dual D sph)) →
      432 ≤ Pay.capacity (dual D sph) (LargeFaces (dual D sph)) →
      Loads (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) (mass (dual D sph)) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       (∀ h, ¬Junction.Opening S h) ∧
       Junction.unpaid S = 48 + Junction.spare S + Junction.excess S ∧
       36 + 2 * (∑ h ∈ LargeFaces K, (K.degree h - 9)) ≤ 3 * (Junction.other S).card) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       ¬ Junction.Opportunity S ∧
       36 + 2 * (∑ h ∈ LargeFaces K, (K.degree h - 9)) ≤ 3 * (Junction.outstanding S).card) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       Hinge.Still S ∧ 120 + Hinge.margin K ≤ Hinge.shortage K ∧
         Hinge.shortage K ≤ Hinge.outside K + 6 * (Hinge.centres K).card) →
      (let K := dual D sph
       ∃ p v, K.degree p = 5 ∧ K.Adj p v ∧ (K.degree v = 6 ∨ 8 ≤ K.degree v)) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       ¬ Plate.Supplies S ∧
       (Hinge.Branch.RegularAtTriangles K →
         Hinge.Branch.Clear S ∧
           120 + 6 * Hinge.Branch.Wide.surplus K ≤ Hinge.Branch.Wide.exposure K ∧
           30 ≤ Hinge.Branch.Wide.contacts K)) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       Hinge.Branch.Clear S ∧ 120 ≤ Hinge.Branch.Border.risk K ∧
         20 ≤ Hinge.Branch.Border.incidences K) →
      (let K := dual D sph
       let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
       120 + 5 * (Hinge.Branch.Relief.longRims K : ℤ) ≤ Hinge.Branch.Relief.leftOver S ∧
         24 + 2 * (Hinge.Branch.Relief.sevens K).card +
           Hinge.Branch.Relief.longRims K ≤ Hinge.Branch.Relief.meet K) →
      (let K := dual D sph
       120 + 5 * Hinge.Branch.Relief.longRims K ≤
         6 * Hinge.Branch.Wide.contacts K + Hinge.Branch.Mix.loss K ∧
       120 + 5 * Hinge.Branch.Relief.longRims K ≤ 6 * Hinge.Branch.Mix.contacts K ∧
       20 ≤ Hinge.Branch.Wide.contacts K + (Hinge.Branch.Mix.junctions K).card) →
      (let K := dual D sph
       48 + 2 * Hinge.Branch.Relief.longRims K ≤
         2 * Hinge.Branch.Wide.contacts K + (Hinge.Branch.Axis.bad K).card) →
      (let uniq := unique_edges D sph g six.1
       Responses (Port.Height.Flood.turn D sph uniq) (geometry D sph uniq g six)) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_credit
  intro V _ _ G _ D sph six size g all supply one three joint many cap prev loads cuts
    points old high wide border relief mix axis response r U state
  by_contra fail
  have no : ¬TaitColorable G := fun h => fail (gain_of_tait g state.narrow h)
  have er := erase_single D sph g all
  obtain ⟨a,b,c,s,hs⟩ := exposure_needed D sph g six er no
  refine fail (solve G D sph six size g all supply one three joint ⟨a,b,c,s,hs,?_⟩ many cap
    prev loads cuts points old high wide border relief mix axis response r U state)
  intro u sub ne
  refine ⟨pool_start D sph er hs sub ne,?_⟩
  intro p ok
  obtain ⟨t,q,h,rest⟩ := pool_product D sph g six hs sub ok
  refine ⟨t,q,?_,h,rest⟩
  by_contra miss
  have read : Moment.ReadsGraph D (dual D sph) := fun _ _ => Iff.rfl
  apply no
  refine read.colour sph g (show Vertex.Proper (dual D sph) q from ?_)
  intro x y e
  exact h.ok ⟨fun m => miss ⟨x,m⟩,fun m => miss ⟨y,m⟩,e⟩

end
end Sphere
end FourColor.Augment.Local.Straight
