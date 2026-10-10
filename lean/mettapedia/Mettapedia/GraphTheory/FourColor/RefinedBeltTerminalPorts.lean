import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralContinuation
import Mettapedia.GraphTheory.FourColor.ZigzagTubeCursorTrace

/-!
# Original terminal ports of the complete refined belt

Every literal tube traversal lifts through its embedded stars. Consequently
its output is the original facial cursor, with no new boundary origin.
At the last refined row, the actual opposite darts belong to the southern
cap at the explicitly reversed segments. These are the ports retained by
phase shortening, not a separately chosen model interface.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedBeltTerminalPorts

open ZigzagRing GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype

private theorem trace_terminal_congr (w : ℕ) [NeZero w]
    (T U : HiddenTangle (Fin w) (Fin w)) (same : T = U) (n : ℕ) :
    (∃ R : CorridorTrace w T.data n, R.terminal = id) ↔
      (∃ R : CorridorTrace w U.data n, R.terminal = id) := by
  subst U
  rfl

/-- Serial construction retains the identical terminal column. -/
theorem tube_trace_terminal (w n : ℕ) [NeZero w] :
    ∃ R : CorridorTrace w (tube w n).data n, R.terminal = id := by
  induction n with
  | zero => exact ⟨ring_trace w,rfl⟩
  | succ n ih =>
    apply (trace_terminal_congr w _ _ (tube_succ w n) (n+1)).mpr
    obtain ⟨R,terminal⟩ := ih
    exact ⟨R.append w (tube w n).data (tube_boundary_three w n),terminal⟩

section Source
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {w : ℕ} [NeZero w]
  {A I : Type} {P : TwoSidedOpenTangleData A I (Fin w) (Fin w)}
  {inner : V → Prop} {n : ℕ}
  (R : CorridorTrace w P n) (S : TubeSlab.SlabOf RS P inner)
  (rotation : S.RotationCompatible)

include rotation in
private theorem source_crossing (r : ℕ) (hr : r ≤ n) (i : Fin w) :
    S.ι (R.output r i) = RS.rho (RS.rho (RS.alpha (RS.rho (S.ι (R.entry r i))))) := by
  obtain ⟨a,first,last⟩ := R.crossing r hr i
  have hfirst : S.ι (.inl a) = RS.rho (S.ι (R.entry r i)) := by
    rw [←first,rotation]
  rw [←last,←rotation,←rotation,←S.alpha_interior,hfirst]

private theorem source_entry_next (r : ℕ) (hr : r < n) (i : Fin w) :
    S.ι (R.entry (r+1) i) = RS.alpha (S.ι (R.output r i)) := by
  obtain ⟨H,p,output⟩ := R.hexagonal r hr i
  have matched := R.matched r hr i
  rw [output] at matched
  change Sum.inl (P.interiorAlpha (H.dart p)) = R.entry (r+1) i at matched
  rw [←matched,←S.alpha_interior,output]

include rotation in
/-- Every observed output is the same original cursor through the embedded stars. -/
theorem source_output (r : ℕ) (hr : r ≤ n) (i : Fin w) :
    S.ι (R.output r i) =
      (corridorAdvance (RS := RS))^[r+1] (RS.alpha (S.ι (.inr (.inl i)))) := by
  induction r with
  | zero =>
    simpa only [Nat.zero_add,R.first,Function.iterate_one,corridorAdvance,
      RS.alpha_involutive]
      using source_crossing R S rotation 0 (by omega) i
  | succ r ih =>
    rw [source_crossing R S rotation (r+1) hr i,source_entry_next R S r (by omega) i]
    change corridorAdvance (S.ι (R.output r i)) = _
    rw [ih (by omega)]
    exact (Function.iterate_succ_apply' _ (r+1) _).symm

end Source

variable {k : ℕ} [NeZero k]

/-- Input alignment fixes the entire tube's output origin in the source. -/
theorem aligned_output (n : ℕ)
    (S : TubeSlab.SlabOf (map k) (tube (5*k) n).data north)
    (rotation : S.RotationCompatible)
    (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)
    (i : Fin (5*k)) : S.ι (.inr (.inr i)) = cut.cursor (n+1) i := by
  obtain ⟨R,terminal⟩ := tube_trace_terminal (5*k) n
  have h := source_output R S rotation n le_rfl i
  have hi : R.terminal i = i := congrFun terminal i
  rw [R.finish,hi,input i] at h
  exact h

/-- The complete last row crosses the original coarse edge to the south cap. -/
theorem last_row_mate (c : Fin (5*k)) :
    (map k).alpha (dart (b ⟨k-1,by have := NeZero.pos k; omega⟩ c)
      (outSide ⟨k-1,by have := NeZero.pos k; omega⟩ (column c).2)) =
      (((column c).1,3),TriangularCellSubdivision.boundaryDart 1
        (TriangularCellSubdivision.reverse (column c).2)) := by
  let s := (column c).2
  have last : ¬ k-1+s.val+1 < k := by have := NeZero.pos k; omega
  have index : k-1+s.val+1-k = s.val := by have := NeZero.pos k; omega
  have edge : dart (b ⟨k-1,by have := NeZero.pos k; omega⟩ c)
      (outSide ⟨k-1,by have := NeZero.pos k; omega⟩ (column c).2) =
      (((column c).1,2),TriangularCellSubdivision.boundaryDart 1 s) := by
    simp [b,rowB,outSide,s,dart,TriangularCellSubdivision.boundaryDart,
      TriangularCellSubdivision.reverse,Cell.up,last,index]
  rw [edge]
  change TriangularRefinement.flip coarse _ = _
  rw [TriangularRefinement.flip_boundary]
  rfl

/-- The retained southern ports have their literal panel and reversed segment,
with the column offset supplied by the source's own cursor. -/
theorem complete_outside_port
    (S : TubeSlab.SlabOf (map k) (tube (5*k) (k-1)).data north)
    (rotation : S.RotationCompatible)
    (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)
    (i : Fin (5*k)) :
    (S.outsidePort (.inr i)).1.1 =
      (((column (-i-(k : Fin (5*k)))).1,3),TriangularCellSubdivision.boundaryDart 1
        (TriangularCellSubdivision.reverse (column (-i-(k : Fin (5*k)))).2)) := by
  change (map k).alpha (S.ι (.inr (.inr i))) = _
  rw [aligned_output (k-1) S rotation input i]
  have h := congrArg (map k).alpha (RefinedIcosahedralContinuation.cursor_row (k-1)
    (by have := NeZero.pos k; omega) i)
  have height : k-1+1 = k := by have := NeZero.pos k; omega
  simpa only [height] using h.trans
    (last_row_mate (-i-((k-1+1 : ℕ) : Fin (5*k))))

/-- Both retained interfaces are derived from the literal refined source.
Global short-face geometry remains an explicit input to tube recognition. -/
theorem supplied_complete_ports (short : RefinedIcosahedralSeam.ShortFaces (k := k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) (k-1)).data north,
      S.RotationCompatible ∧
      (∀ i, (S.outsidePort (.inl i)).1.1 =
        capDart (column (-i)).1 (column (-i)).2) ∧
      (∀ i, (S.outsidePort (.inr i)).1.1 =
        (((column (-i-(k : Fin (5*k)))).1,3),TriangularCellSubdivision.boundaryDart 1
          (TriangularCellSubdivision.reverse (column (-i-(k : Fin (5*k)))).2))) := by
  obtain ⟨S,rotation,input⟩ := RefinedIcosahedralContinuation.literal_belt short
  refine ⟨S,rotation,?_,complete_outside_port S rotation input⟩
  intro i
  exact (input i).trans (order_dart i)

end
end Mettapedia.GraphTheory.FourColor.RefinedBeltTerminalPorts
