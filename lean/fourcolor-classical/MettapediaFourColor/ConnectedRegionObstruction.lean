import MettapediaFourColor.TriangleColourPropagation

/-!
# Three-colourable exteriors can still force incompatible fourth colours

Triangle propagation in the exterior can make each of two adjacent
interior vertices see all three exterior colours. Both would then need
the fourth colour. This excludes every polygonal reduction supported in
the chosen region, even when its exterior is three-colourable.
-/
namespace FourColor.ConnectedRegionObstruction
open Mettapedia.GraphTheory.FourColor EulerianSphere PolygonHoleBatch
open GoertzelV24FaceDualConnectedness TriangleColourPropagation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) (outside : Set V)

structure ForcedPair where
  triangle : Fin 3 → ↥outside
  triangle_edges : ∀ i j, i ≠ j → G.Adj (triangle i).val (triangle j).val
  left : V
  right : V
  adjacent : G.Adj left right
  leftNeighbour : Fin 3 → ↥outside
  rightNeighbour : Fin 3 → ↥outside
  left_edges : ∀ i, G.Adj left (leftNeighbour i).val
  right_edges : ∀ i, G.Adj right (rightNeighbour i).val
  left_chain : ∀ i, Relation.ReflTransGen (SameThird (G.induce outside))
    (leftNeighbour i) (triangle i)
  right_chain : ∀ i, Relation.ReflTransGen (SameThird (G.induce outside))
    (rightNeighbour i) (triangle i)

lemma forced_fourth (a : Fin 3 → Fin 4) (x : Fin 4)
    (three : ∀ i, a i ≠ 3) (distinct : Function.Injective a)
    (excluded : ∀ i, x ≠ a i) : x = 3 := by
  revert a x
  decide +kernel

/-- Only the exterior avoids colour four; the interior is free to use all
four colours. The two forced values concern the same complete field. -/
theorem no_extension (obstruction : ForcedPair G outside)
    (C : G.Coloring (Fin 4)) (three : ∀ v : ↥outside, C v.val ≠ 3) : False := by
  let D : (G.induce outside).Coloring (Fin 3) := .mk
    (fun v => ⟨(C v.val).val,by
      have bound := (C v.val).isLt
      have ne : (C v.val).val ≠ 3 := fun h => three v (Fin.ext h)
      omega⟩)
    (by
      intro v w edge same
      exact C.valid edge (Fin.ext (congrArg (fun z : Fin 3 => z.val) same)))
  have chain_eq {a b : ↥outside}
      (chain : Relation.ReflTransGen (SameThird (G.induce outside)) a b) :
      C a.val = C b.val := by
    have same := propagated_colour (G.induce outside) D chain
    exact Fin.ext (congrArg (fun z : Fin 3 => z.val) same)
  have distinct : Function.Injective (fun i => C (obstruction.triangle i).val) := by
    intro i j same
    by_contra different
    exact C.valid (obstruction.triangle_edges i j different) same
  have left : C obstruction.left = 3 := forced_fourth _ _
    (fun i => three (obstruction.triangle i)) distinct (by
      intro i same
      exact C.valid (obstruction.left_edges i)
        (same.trans (chain_eq (obstruction.left_chain i)).symm))
  have right : C obstruction.right = 3 := forced_fourth _ _
    (fun i => three (obstruction.triangle i)) distinct (by
      intro i same
      exact C.valid (obstruction.right_edges i)
        (same.trans (chain_eq (obstruction.right_chain i)).symm))
  exact C.valid obstruction.adjacent (left.trans right.symm)

variable {E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {n : ℕ} {hubs : Fin n → V}

/-- Every cancelling output would reconstruct the impossible complete
field, so the obstruction rules out all supported ear/filling programs. -/
theorem excludes_cancellation (out : Output R hubs) (admitted : Admissible R hubs)
    (allowed : Set V) (inside : ∀ i, hubs i ∈ allowed)
    (obstruction : ForcedPair (rotationPrimalGraph R) allowedᶜ) : ¬ out.Cancel := by
  intro cancel
  have even : EvenDegrees out.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [out.parity]
    exact cancel (out.retained x).val (out.retained x).property
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  apply no_extension _ _ obstruction (out.reconstruct admitted C)
  intro v same
  have kept : v.val ∈ Kept hubs := fun i equal => v.property (equal.symm ▸ inside i)
  let w := out.retained.symm ⟨v.val,kept⟩
  have value := out.reconstruct_kept admitted C w
  have atVertex : (out.retained w).val = v.val :=
    congrArg Subtype.val (out.retained.apply_symm_apply _)
  rw [atVertex,same] at value
  have impossible := congrArg Fin.val value
  have bound := (C w).isLt
  change 3 = (C w).val at impossible
  omega

end
end FourColor.ConnectedRegionObstruction
