import MettapediaFourColor.LocalPortTieAccount
import MettapediaFourColor.LocalPortMomentDisk
import MettapediaFourColor.LocalPortReverse

/-!
# Realising the cuts on the sphere

The outward walk reads the fan backwards. Reverse its disk
once to use the numbering from the path argument.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Dual EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tieNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {n : ℕ} {x : Face D} {P Y : Index n → Face D}

theorem disk (b : Ordered (rotation D sm) x P Y) :
    PlanarCuts (Moment.erase (graph D sm) (cut x P)) (ring P Y) := by
  let z (i : Fin (n + 6)) := ring P Y (-i)
  have length (i : Fin (n + 6)) : i + 1 + 1 ≠ i := by
    intro e
    rw [add_assoc] at e
    have eq : (1 : Fin (n + 6)) + 1 = 0 := add_left_cancel (e.trans (add_zero _).symm)
    have h := congrArg Fin.val eq
    rw [Fin.val_add,Fin.val_one,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at h
    omega
  have inv (i : Fin (n + 6)) : -(i + 1) + 1 = -i := by abel
  have back : PlanarCuts (Moment.erase (graph D sm) (cut x P)) z := by
    refine Moment.Native.planar_disk D sm (I := cut x P) (h := x) (.inl rfl)
      (b.row.spoke 0) ?_ (fun _ _ h => neg_injective (b.row.unique h))
      length (fun _ => b.row.out _) ?_ ?_
    · rintro _ (eq|⟨i,_,rfl⟩)
      · exact .inl eq
      exact .inr (b.row.spoke i)
    · intro i
      simpa only [z,inv] using b.list (-(i + 1))
    intro v s t a off out c
    obtain ⟨i,f,g⟩ := b.account v t s a out off c
    refine ⟨-(i + 1),?_,?_⟩
    · simpa only [z,neg_neg] using g
    simpa only [z,inv,neg_neg] using f
  simpa only [z,neg_neg] using back.reverse

end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
