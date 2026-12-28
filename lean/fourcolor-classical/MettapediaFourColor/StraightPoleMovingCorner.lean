import MettapediaFourColor.LocalPortMultiArcPocket
import MettapediaFourColor.StraightPoleMultiArc

/-!
# Reconstruct through a moving corner with any set of visible petals
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual Height.Flood RimWord Fin.NatCast

open Port.Wheel.Parallel.Ternary
open GeometricWheelIndependentHats (seam)
open PhysicalKempeBoundary

variable {n s : ℕ} {keep : Index n → Bool} {O : Layout n (s+1)}
  (d : G.Dart) (degree : G.degree d.fst = n + 5)

theorem through_field (disk : MultiDisks geo) (start : LowOpen G)
    (plan : MultiArc.Plan keep O)
    (run : ∀ i : Index n, keep i = false → G.degree (petal R d (-i)) = O.width i + 4)
    (seed : ∃ i, keep i = false ∧ O.width i ≤ 2)
    (j : Index n) (l : keep (j-1) = false) (r : keep j = false)
    (five : G.degree (seam R geo d degree (-j)) = 5)
    (win : Through keep O j) : ∃ q, Vertex.Proper G q := by
  obtain ⟨i,hi,small⟩ := seed
  obtain ⟨p,h⟩ := start (petal_adjacent R d (-i)) (by rw [run i hi]; omega)
  have ok : Vertex.Proper (MultiArc.graph keep R d) p := fun {v w} e =>
    h e.2.2 (fun t => e.1 (.inl t)) (fun t => e.2.1 (.inl t))
      (fun t => e.1 (.inr ⟨_,hi,t⟩)) (fun t => e.2.1 (.inr ⟨_,hi,t⟩))
  let u := fun j : Index n => G.degree (petal R d (-j)) - 4
  have low (j : Index n) : 5 ≤ G.degree (petal R d (-j)) := geo.minimum_degree _
  have pos (j) : 0 < u j := Nat.sub_pos_of_lt (low j)
  have same (j) (hj : keep j = false) : u j = O.width j := by
    unfold u
    rw [run j hj,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := plan.fit u pos same
  have prof (j : Index n) : G.degree (petal R d (-j)) = L.width j + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low j))).symm
  have cut := disk a d degree prof
  obtain ⟨t,P,left,right⟩ := MultiArc.pocket a geo d degree prof j l r
    (by rw [L.seam_eq geo d degree prof a.full]; exact five)
  obtain ⟨q,hq,fit⟩ := (RimStep.can_reach cut).mp (P.apply cut left right ok win)
  obtain ⟨field,_⟩ := MultiArc.restore a geo d degree prof hq fit
  exact ⟨fun v => palette (field v),
    fun _ _ e eq => field.valid e (palette.injective eq)⟩

end
end FourColor.Augment.Local.Straight.Surround
