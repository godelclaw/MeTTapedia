import MettapediaFourColor.EmbeddedPermutationCore
import Mettapedia.GraphTheory.FourColor.MapEulerDefect

/-!
# Planarity after suppressing unmarked vertex arcs

The induced core uses first return along the actual rotation. A handle
created in that core would also be created by the corresponding ambient
edge insertion. Thus a planar selected edge presentation remains planar
on its literal dart carrier; no topology oracle is supplied.
-/

namespace FourColor.EmbeddedCorePlanarity

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24MapEulerBound GoertzelV24WordReachability
open PlanarMapBoundaryRestriction MapEulerDefect EmbeddedPermutationCore

noncomputable section
attribute [local instance] Classical.propDecidable

variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem face_positions (rho : Perm D) (e : A ↪ D) (edges : List (A × A)) (i j : A) :
    (rho * swapProduct (mapEdges e edges)).SameCycle (rho (e i)) (rho (e j)) ↔
      (returnCode rho e * swapProduct edges).SameCycle
        (returnCode rho e i) (returnCode rho e j) := by
  let t := swapProduct edges
  have ambient (x : A) : rho (e x) =
      (rho * swapProduct (mapEdges e edges)) (e (t⁻¹ x)) := by
    rw [Perm.mul_apply,product_image]
    simp [t]
  have core (x : A) : returnCode rho e x =
      (returnCode rho e * swapProduct edges) (t⁻¹ x) := by
    simp [Perm.mul_apply,t]
  rw [ambient i,ambient j,core i,core j,
    sameCycle_apply_left,sameCycle_apply_right,sameCycle_apply_left,sameCycle_apply_right]
  exact faces_iff rho e (returnCode rho e) rfl edges _ _

theorem plane_return (rho : Perm D) (e : A ↪ D) (edges : List (A × A))
    (distinct : ∀ p ∈ edges, p.1 ≠ p.2)
    (planar : PlaneEdges rho (mapEdges e edges)) :
    PlaneEdges (returnCode rho e) edges := by
  induction edges with
  | nil => exact (plane_iff_defect_zero _ _).mpr (defect_nil _)
  | cons pair rest ih =>
    have ambientDistinct : ∀ p ∈ mapEdges e (pair :: rest), p.1 ≠ p.2 := by
      intro p member
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
      exact fun eq => distinct q hq (e.injective eq)
    have step := plane_tail_and_split rho (e pair.1,e pair.2) (mapEdges e rest)
      ambientDistinct planar
    have previous := ih (fun p hp => distinct p (List.mem_cons_of_mem pair hp)) step.1
    have noHandle : ¬ CreatesHandle (returnCode rho e) pair rest := by
      rintro ⟨connected,separated⟩
      apply separated
      exact (face_positions rho e rest pair.1 pair.2).mp
        (step.2 (reachable_image rho e _ rfl rest connected))
    apply (plane_iff_defect_zero _ _).mpr
    rw [defect_cons _ _ _ (distinct pair List.mem_cons_self),if_neg noHandle,
      (plane_iff_defect_zero _ _).mp previous,add_zero]

end
end FourColor.EmbeddedCorePlanarity
