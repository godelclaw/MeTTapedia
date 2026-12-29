import MettapediaFourColor.LocalPortLevyTest
import MettapediaFourColor.LocalPortTernaryElbow
import MettapediaFourColor.StraightRunField

/-! # Reading one or two active seams on a single open disk -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

open Wheel
open GeometricWheelIndependentHats (seam)
open Parallel.Ternary
variable {n l : ℕ} {f : W → Ink}

def Active [Finite W] (geo : WheelGeometricDomain.Data R) (e : G.Dart)
    (num : G.degree e.fst = n + 5)
    (O : Layout n (l + 2)) (i : Index n) (j : ℕ) :=
  Row.count O.width i.val = j ∧ 0 < j ∧ j < l ∧
  G.degree (seam R geo e num (-i)) = 5

include geo
theorem restore [Finite W] (arcs : ArcDisks geo) {e : G.Dart} (num : G.degree e.fst = n + 5)
    {O : Layout n (l + 2)} (span : Arc.Span O)
    (run : ∀ i, i ≠ Arc.last n → G.degree (petal R e (-i)) = O.width i + 4)
    {i : Index n} {j : ℕ} (a : Active geo e num O i j)
    (acts : Arc.Via O j ∨ ∃ (i' : Index n) (m : ℕ), Active geo e num O i' m ∧
      RimStep.Apart (Arc.atSlot (s := l) j) (Arc.atSlot m) ∧ Arc.DoubleVia O j m)
    (ok : Vertex.Proper (Moment.erase G (· = e.fst)) f) : ∃ q, Vertex.Proper G q := by
  obtain ⟨count,lo,hi,five⟩ := a
  have adj := petal_adjacent R e (-Arc.last n)
  have hp : Vertex.Proper (Arc.graph G e.fst (petal R e (-Arc.last n))) f := by
    intro x z c
    exact ok ⟨fun t => c.1 ⟨.inl t,t ▸ adj.ne⟩,fun t => c.2.1 ⟨.inl t,t ▸ adj.ne⟩,c.2.2⟩
  let u := fun i : Index n => G.degree (petal R e (-i)) - 4
  have low (i : Index n) : 5 ≤ G.degree (petal R e (-i)) := geo.minimum_degree _
  have pos (i) : 0 < u i := by
    have := low i
    unfold u
    omega
  have same (i) (hi : i ≠ Arc.last n) : u i = O.width i := by
    unfold u
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,w⟩ := Arc.fit O span u pos same
  have prof (i : Index n) : G.degree (petal R e (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  rw [← L.seam_eq geo e num prof w.order i] at five
  have disk := arcs e num O (by omega) w prof
  suffices Nonempty (G.Coloring Color) by
    obtain ⟨field⟩ := this
    exact ⟨fun v => PhysicalKempeBoundary.palette (field v),
      fun _ _ h eq => field.valid h (PhysicalKempeBoundary.palette.injective eq)⟩
  rcases acts with win|⟨i',m,⟨ct,lo',hi',last⟩,gap,win⟩
  · obtain ⟨_,_,field,_⟩ := Arc.via_colour w geo e num prof i count lo hi five win disk hp
    exact ⟨field⟩
  rw [← L.seam_eq geo e num prof w.order i'] at last
  obtain ⟨_,_,field,_⟩ := Arc.double_colour w geo e num prof i i' count ct lo hi lo' hi'
    gap five last win disk hp
  exact ⟨field⟩

theorem inner_seam [Fintype W] (sub : s ⊆ Fives G) (e : G.Dart)
    (num : G.degree e.fst = n + 5)
    (i : Index n) (adj : G.Adj (petal R e (-i)) (petal R e (-i + 1)))
    (m : Inside G s (petal R e (-i)) (petal R e (-i + 1)) ∨
      Inside G s (petal R e (-i + 1)) (petal R e (-i))) :
    G.degree (seam R geo e num (-i)) = 5 := by
  have a := WheelHatReading.left_adj R e geo.cyclic num geo.triangular
    (fun _ => geo.minimum_degree _) (-i)
  have b := WheelHatReading.right_adj R e geo.cyclic num geo.triangular
    (fun _ => geo.minimum_degree _) (-i)
  rcases m with m|m
  · exact (Finset.mem_filter.mp (sub (marked geo m adj a b))).2
  exact (Finset.mem_filter.mp (sub (marked geo m adj.symm b a))).2

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
