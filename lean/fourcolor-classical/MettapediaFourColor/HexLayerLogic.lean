import MettapediaFourColor.HexLayerRows
import MettapediaFourColor.HexLayerProjection
import MettapediaFourColor.HexLayerTurns

/-!
# The two old interfaces must overlap after exposing the third
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar

/-- Both sides answer each contracted cap and are closed under
the indicated questions about the opposite return. -/
def Regular (f : ℕ → Bool) : Prop :=
  (∀ r ∈ jobs, r.2.2.any f = true) ∧
  ∀ r ∈ inside, (!f r.1 || r.2.2.2.any f) = true

/-- Only one direction of witness transport from the seven-cycle
is required. Each transfer supplies all three missing sites. -/
def Expanded (f h : ℕ → Bool) : Prop :=
  seeds.any h = true ∧
  (∀ r ∈ outside, (!h r.1 || r.2.2.2.any h) = true) ∧
  ∀ r ∈ transfers, (!h r.1 || f r.2.1) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9600000 in
-- Unroll the signed clauses of the three support sets. The solver
-- suggests unit propagations for ordinary kernel checking.
theorem consistent (f g h : ℕ → Bool) :
    ¬ (Regular f ∧ Regular g ∧ Expanded f h ∧
      ∀ n ∈ names, (!f n || !g n) = true) := by
  intro b
  simp only [Regular,Expanded,jobs,inside,seeds,outside,transfers,names,
    List.forall_mem_cons,List.any_cons,List.any_nil,Bool.or_false] at b
  refute_rows b

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
