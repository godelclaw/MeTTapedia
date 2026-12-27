import MettapediaFourColor.LocalPortFloodComplete
import MettapediaFourColor.LocalEscort
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphTaitBridge

/-!
# Five and six on all actual facial orbits

Euler gives the size requirement. Cyclic five-edge connectivity then
gives girth. This supplies every input to the wheel argument except
the condition on exact five-cuts, which is explicit below.
-/
namespace FourColor.Augment.Local.Port.Height.Flood

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24SimpleGraphFaceDualConnectedness GoertzelV24CubicSmallBoundaryCycle

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (sph : BridgelessSphericalCubicMapData data.toRotationSystem)

include sph in
theorem twenty_of_lower (lower : ∀ f, 5 ≤ ShortFaces.size data.toRotationSystem f) :
    20 ≤ Fintype.card V := by
  let R := data.toRotationSystem
  have n : 5 * Fintype.card (OrbitFace R) ≤
      ∑ face : OrbitFace R, (orbitFaceDarts R face).card := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun face _ => lower face)
  rw [sum_card_orbitFaceDarts_eq_card_darts] at n
  have t := R.card_darts_eq_three_times_card_vertices sph.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sph.spherical.euler
  change (Fintype.card V : Int) - Fintype.card G.edgeSet +
    Fintype.card (OrbitFace R) = 2 at a
  omega

include sph in
theorem geometry_of_lower (five : CyclicallyFiveEdgeConnected G)
    (lower : ∀ f, 5 ≤ ShortFaces.size data.toRotationSystem f) : Geometry G := by
  have n := twenty_of_lower data sph lower
  have reg := data.toRotationSystem_isCubic_iff.mp sph.spherical.cubic
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive data
    (fun i => (degree_instance_independent i _ _).trans (reg i)) five (by omega)
  have conn := sph.primalConnected
  rw [rotationPrimalGraph_toRotationSystem_eq] at conn
  exact ⟨fun i => (degree_instance_independent i _ _).trans (reg i),
     fun {a b d} => tri a b d,
     fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
     conn,by omega⟩

include sph in
theorem five_six_orbits (six : CubicDualInternallySixConnected G)
    (periods : ∀ d, (data.toRotationSystem.faceOrbit d).card = 5 ∨
      (data.toRotationSystem.faceOrbit d).card = 6) :
    RotationSystemTaitColorable data.toRotationSystem := by
  have sizes (f) : 5 ≤ ShortFaces.size data.toRotationSystem f ∧
      ShortFaces.size data.toRotationSystem f ≤ 6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq data.toRotationSystem f
    unfold ShortFaces.size
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    rcases periods d with h|h <;> omega
  have g := geometry_of_lower data sph six.1 (fun f => (sizes f).1)
  exact (rotationSystemTaitColorable_iff_graphTaitColorable data).mpr
    (five_six_colour data sph g six (fun f => (sizes f).2))

end
end FourColor.Augment.Local.Port.Height.Flood
