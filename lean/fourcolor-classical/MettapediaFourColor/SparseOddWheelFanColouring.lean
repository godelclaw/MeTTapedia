import MettapediaFourColor.SparseOddWheelControl
import MettapediaFourColor.FanHoleBatchWitness
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Independent fan fillings colour the saved sparse native child

Eleven actual fan sites turn its forty-two-vertex graph into one smaller
Eulerian sphere. Only the centres and root darts are chosen. The complete
colouring is reconstructed by the uniform fan theorem, without a smaller
colouring assumption or a table of colour assignments.
-/
namespace FourColor.SparseOddWheelFanColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleBatch
open SparseOddWheelControl

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local notation "R" => rotation.toRotationSystem

private theorem native_degree (v : V) : degree R v = graph.degree v :=
  EulerianSimpleColouring.degree graph rotation v

private theorem native_primal : rotationPrimalGraph R = graph :=
  EulerianSimpleColouring.primal graph rotation

private def roots : Fin 11 → V × V := ![(5,13),(9,27),(12,1),(16,38),(19,33),
  (21,27),(23,17),(28,40),(32,29),(35,15),(37,36)]

private def isHex (i : Fin 11) : Bool := decide (3 ≤ i.val)

private theorem root_edge : ∀ i : Fin 11, graph.Adj (roots i).1 (roots i).2 := by
  decide +kernel

private def dart (i : Fin 11) : graph.Dart := ⟨roots i,root_edge i⟩

private theorem arity (i : Fin 11) : degree R ((R).vertOf (dart i)) =
    FanHoleStencil.size (isHex i) := by
  change degree R (roots i).1 = _
  rw [native_degree,degree_length]
  exact (by decide +kernel : ∀ i : Fin 11,
    (star (roots i).1).length = FanHoleStencil.size (isHex i)) i

private theorem neighbour_read (i : Fin 11) (j : Fin (FanHoleStencil.size (isHex i))) :
    FanHoleStar.neighbour R (dart i) j = FiniteStarRotation.walk star (roots i).1 j.val
      (roots i).2 :=
  (FiniteStarRotation.pow_reading star symmetric loopless steps outer j.val (dart i)).2

private def sites (i : Fin 11) : Site R where
  hexagon := isHex i
  dart := dart i
  arity := arity i
  boundary := by
    intro j k same
    have allowed : FanHoleStencil.size (isHex i) = 5 ∨ FanHoleStencil.size (isHex i) = 6 :=
      by cases isHex i <;> simp [FanHoleStencil.size]
    apply FanHoleStar.spoke_injective R (dart i) (ofSimple rotation sphere) (arity i) allowed
    apply SimpleGraph.Dart.ext
    exact Prod.ext ((FanHoleStar.spoke_source R (dart i) j).trans
      (FanHoleStar.spoke_source R (dart i) k).symm) same

private theorem separate : Independent R sites := by
  intro i j distinct
  change (roots i).1 ≠ (roots j).1 ∧ ¬ (rotationPrimalGraph R).Adj (roots i).1 (roots j).1
  rw [native_primal]
  exact (by decide +kernel : ∀ i j : Fin 11, i ≠ j →
    (roots i).1 ≠ (roots j).1 ∧ ¬ graph.Adj (roots i).1 (roots j).1) i j distinct

private def hit (u v : V) : ℕ := if u.val = v.val then 1 else 0

private def contribution (i : Fin 11) (v : V) : ℕ :=
  let n := FanHoleStencil.size (isHex i)
  hit (FiniteStarRotation.walk star (roots i).1 1 (roots i).2) v +
    hit (FiniteStarRotation.walk star (roots i).1 (n - 1) (roots i).2) v +
    hit (roots i).2 v * (n % 2)

private theorem contribution_eq (i : Fin 11) (v : V) :
    (sites i).contribution v = contribution i v := by
  have first : (1 : Fin (FanHoleStencil.size (isHex i))).val = 1 := by
    cases isHex i <;> decide
  have last : (-1 : Fin (FanHoleStencil.size (isHex i))).val =
      FanHoleStencil.size (isHex i) - 1 := by
    cases isHex i <;> decide
  change FanHoleStar.parityContribution (n := FanHoleStencil.size (isHex i)) R (dart i) v = _
  simp only [FanHoleStar.parityContribution,neighbour_read,first,last,Fin.val_zero,
    FiniteStarRotation.walk,contribution,hit,Fin.val_inj]
  by_cases same : (roots i).2 = v <;> simp [same]

private theorem cancel : Cancel sites := by
  intro v kept
  have away : ∀ i : Fin 11, v ≠ (roots i).1 := kept
  simp only [contribution_eq,native_degree,degree_length]
  exact (by decide +kernel : ∀ v : V, (∀ i : Fin 11, v ≠ (roots i).1) →
    ((star v).length + ∑ i : Fin 11, contribution i v) % 2 = 0) v away

theorem reduction : ∃ out : ParityOutput R sites,
    Fintype.card out.rotation.D + 66 = Fintype.card (R).D ∧
    Fintype.card out.rotation.D < Fintype.card (R).D ∧
    ∃ C : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
      ∀ v : ↥(Kept sites),
        out.reconstruct R sites separate C v.val = (C (out.retained.symm v)).castSucc := by
  obtain ⟨out⟩ := parity_output_exists R sites (ofSimple rotation sphere) separate
  have count := out.darts
  rw [Fintype.card_fin] at count
  have exactCount : Fintype.card out.rotation.D + 66 = Fintype.card (R).D := count
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry
    (out.eulerian R sites cancel).even
  exact ⟨out,exactCount,by omega,C,out.reconstruct_kept R sites separate C⟩

theorem colourable : graph.Colorable 4 := by
  obtain ⟨out,_,_,C,_⟩ := reduction
  rw [← native_primal]
  exact ⟨out.reconstruct R sites separate C⟩

end
end FourColor.SparseOddWheelFanColouring
