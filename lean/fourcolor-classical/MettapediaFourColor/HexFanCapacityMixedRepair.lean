import MettapediaFourColor.HexFanCapacityObstruction
import MettapediaFourColor.FanHoleBatchWitness

/-!
# A joint mixed repair of the same native sphere

Ten hexagonal holes and two pentagonal holes cancel all retained degree
parities. The same actual spherical quotient supplies one complete colouring
for all reconstructed vertices. These twelve geometric root choices are a
positive control for the hexagonal-only obstruction, not a universal supplier.
-/
namespace FourColor.HexFanCapacityMixedRepair
open Mettapedia.GraphTheory.FourColor EulerianSphere FanHoleSite FanHoleBatch
open GoertzelV24FaceDualConnectedness HexFanCapacityGeometry
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

def hub : Fin 12 → V := ![2,5,11,14,17,21,25,29,33,37,39,41]
def root : Fin 12 → V := ![1,1,12,13,16,13,24,26,34,34,40,38]
def hexagon (i : Fin 12) : Bool := decide ((star (hub i)).length = 6)

theorem adjacent : ∀ i, graph.Adj (hub i) (root i) := by decide +kernel

def dart (i : Fin 12) : graph.Dart := ⟨(hub i,root i),adjacent i⟩

theorem arity : ∀ i, degree R (hub i) = FanHoleStencil.size (hexagon i) := by
  simp_rw [native_degree]
  decide +kernel

theorem boundary : ∀ i, Function.Injective
    (FanHoleStar.neighbour (n := FanHoleStencil.size (hexagon i)) R (dart i)) := by
  intro i
  fin_cases i <;> decide +kernel

def sites (i : Fin 12) : Site R where
  hexagon := hexagon i
  dart := dart i
  arity := arity i
  boundary := boundary i

theorem independent : Independent R sites := by
  unfold Independent
  simp_rw [HexFanCapacityGeometry.primal]
  change ∀ i j : Fin 12, i ≠ j → hub i ≠ hub j ∧ ¬graph.Adj (hub i) (hub j)
  decide +kernel

theorem mixed : (Finset.univ.filter fun i : Fin 12 => hexagon i = false).card = 2 := by
  decide +kernel

theorem cancel : Cancel sites := by
  unfold Cancel
  simp_rw [native_degree]
  change ∀ v : V, (∀ i : Fin 12, v ≠ hub i) →
    ((star v).length + ∑ i : Fin 12, (sites i).contribution v) % 2 = 0
  decide +kernel

/-- Actual native geometry, one shared colouring, and seventy-two fewer darts. -/
theorem complete_reconstruction :
    ∃ out : ParityOutput R sites,
    ∃ C : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
    ∃ original : (rotationPrimalGraph R).Coloring (Fin 4),
      Fintype.card out.rotation.D + 72 = Fintype.card R.D ∧
      Fintype.card out.rotation.D < Fintype.card R.D ∧
      (∀ v : ↥(Kept sites), original v.val = (C (out.retained.symm v)).castSucc) ∧
      ∀ i, original (sites i).hub = 3 := by
  obtain ⟨out⟩ := parity_output_exists R sites native_geometry independent
  have even := (ParityOutput.eulerian R sites out cancel).even
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  refine ⟨out,C,out.reconstruct R sites independent C,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using out.darts
  · exact out.strict_darts R sites
  · exact out.reconstruct_kept R sites independent C
  · exact out.reconstruct_removed R sites independent C

end
end FourColor.HexFanCapacityMixedRepair
