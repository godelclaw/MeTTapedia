import MettapediaFourColor.RefinedIcosahedralOddVertices
import MettapediaFourColor.TriangularRefinementCorridorParity
import MettapediaFourColor.FanHoleBatchWitness

/-!
# A supplied joint fan reduction for refined icosahedral spheres

Six matched coarse edges supply independent corridors. Their terminal
parity flips meet the twelve odd vertices exactly once. The resulting
native sphere is Eulerian and strictly smaller; one complete colouring
reconstructs across all holes with shared boundary values preserved.
-/

namespace FourColor.RefinedIcosahedralCorridors

open Mettapedia.GraphTheory.FourColor RefinedIcosahedralBelt
open TriangularRefinementCoordinates GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleBatch
open HexagonalParityTransport
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable (m : ℕ) [NeZero m]

def sites (p : Fin 6 × (Fin m × Bool)) :
    FanHoleSite.Site (RefinedIcosahedralLabels.rotation (3*m)) :=
  corridorSite RefinedIcosahedralLabels.labels (cell p.1) m
    (RefinedIcosahedralLabels.two (3*m))
    (RefinedIcosahedralLabels.corners_distinct (cell p.1))
    (edge_corners_distinct (cell p.1)) p.2.1 p.2.2

theorem sites_hub (p : Fin 6 × (Fin m × Bool)) : (sites m p).hub = centre m p := rfl

theorem sites_independent (large : 2 ≤ m) :
    Independent (RefinedIcosahedralLabels.rotation (3*m)) (sites m) := by
  intro p q different
  exact ⟨fun same => different (centres_injective m large same),
    centres_independent m large p q⟩

theorem endpoint_indicator_sum (v : OrbitFace (map (3*m))) :
    (∑ q : Fin 6 × Fin 2, indicator (endpoint (3*m) q) v) =
      if degree (RefinedIcosahedralLabels.rotation (3*m)) v = 5 then 1 else 0 := by
  by_cases five : degree (RefinedIcosahedralLabels.rotation (3*m)) v = 5
  · obtain ⟨q,rfl⟩ := (five_iff_endpoint (3*m) v).mp five
    simp [indicator,(endpoints_injective (3*m)).eq_iff,endpoint_degree]
  · have absent (q : Fin 6 × Fin 2) : endpoint (3*m) q ≠ v := by
      intro same
      exact five ((five_iff_endpoint (3*m) v).mpr ⟨q,same⟩)
    simp [indicator,absent,five]

theorem joint_parity (v : OrbitFace (map (3*m))) :
    (∑ p : Fin 6 × (Fin m × Bool), (sites m p).contribution v) % 2 =
      if degree (RefinedIcosahedralLabels.rotation (3*m)) v = 5 then 1 else 0 := by
  have each (c : Fin 6) :
      (∑ p : Fin m × Bool, (sites m (c,p)).contribution v) % 2 =
      (indicator (endpoint (3*m) (c,0)) v + indicator (endpoint (3*m) (c,1)) v) % 2 :=
    corridor_endpoint_parity m (RefinedIcosahedralLabels.two (3*m))
      RefinedIcosahedralLabels.labels (cell c)
      (RefinedIcosahedralLabels.corners_distinct (cell c))
      (edge_corners_distinct (cell c)) v
  have pairSum : (∑ q : Fin 6 × Fin 2, indicator (endpoint (3*m) q) v) =
      ∑ c : Fin 6, (indicator (endpoint (3*m) (c,0)) v +
        indicator (endpoint (3*m) (c,1)) v) := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  rw [Fintype.sum_prod_type,Finset.sum_nat_mod]
  simp_rw [each]
  rw [← Finset.sum_nat_mod,← pairSum,endpoint_indicator_sum]
  split_ifs <;> decide

theorem sites_cancel : Cancel (sites m) := by
  intro v _kept
  have total := joint_parity m v
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (map (3*m)) v
  have sizes := TriangularRefinementFaceLengths.short_faces_of_coarse (k := 3*m) coarse
    (fun q => Or.inl (RefinedIcosahedralFaceSupply.coarse_face_five q)) d
  change ((map (3*m)).faceOrbit d).card = 5 ∨ ((map (3*m)).faceOrbit d).card = 6 at sizes
  rw [← RefinedIcosahedralLabels.degree_dart] at sizes
  rcases sizes with five | six
  · simp only [five,ite_true] at total ⊢
    omega
  · simp only [six,show (6 : ℕ) ≠ 5 by decide,ite_false] at total ⊢
    omega

/-- Geometry alone supplies the complete simultaneous quotient and exact
dart descent. No minimal-counterexample or colourability input is used. -/
theorem eulerian_output (large : 2 ≤ m) :
    ∃ out : ParityOutput (RefinedIcosahedralLabels.rotation (3*m)) (sites m),
      EvenDegrees out.rotation ∧
      Fintype.card out.rotation.D + 72*m =
        Fintype.card (RefinedIcosahedralLabels.rotation (3*m)).D := by
  obtain ⟨out⟩ := parity_output_exists _ _ (RefinedIcosahedralLabels.geometry (3*m))
    (sites_independent m large)
  refine ⟨out,(ParityOutput.eulerian _ _ out (sites_cancel m)).even,?_⟩
  have count := out.darts
  rw [number_of_centres] at count
  simpa only [← Nat.mul_assoc,show 6*12 = 72 by decide] using count

theorem four_colourable (large : 2 ≤ m) :
    (rotationPrimalGraph (RefinedIcosahedralLabels.rotation (3*m))).Colorable 4 :=
  FanHoleBatch.four_colourable _ (RefinedIcosahedralLabels.geometry (3*m)) (sites m)
    (sites_independent m large) (sites_cancel m)

/-- The same complete output colouring determines every retained colour.
All centres are restored in the fourth colour, with strict actual descent. -/
theorem complete_reconstruction (large : 2 ≤ m) :
    ∃ out : ParityOutput (RefinedIcosahedralLabels.rotation (3*m)) (sites m),
    ∃ C : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
    ∃ original : (rotationPrimalGraph (RefinedIcosahedralLabels.rotation (3*m))).Coloring (Fin 4),
      Fintype.card out.rotation.D + 72*m =
          Fintype.card (RefinedIcosahedralLabels.rotation (3*m)).D ∧
      Fintype.card out.rotation.D < Fintype.card (RefinedIcosahedralLabels.rotation (3*m)).D ∧
      (∀ v : ↥(Kept (sites m)), original v.val = (C (out.retained.symm v)).castSucc) ∧
      ∀ p, original (sites m p).hub = 3 := by
  obtain ⟨out,even,descent⟩ := eulerian_output m large
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  refine ⟨out,C,out.reconstruct _ _ (sites_independent m large) C,descent,?_,?_,?_⟩
  · have positive := NeZero.pos m
    omega
  · exact out.reconstruct_kept _ _ (sites_independent m large) C
  · exact out.reconstruct_removed _ _ (sites_independent m large) C

end
end FourColor.RefinedIcosahedralCorridors
