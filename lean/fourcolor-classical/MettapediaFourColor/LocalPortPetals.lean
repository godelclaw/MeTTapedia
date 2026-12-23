import MettapediaFourColor.LocalPortRosette
import MettapediaFourColor.EvenWheelNativeRepair

/-!
# Reading a pentagon and five hexagons in the native dual

Number the petals in reverse order about the hub. Each owns two
exterior positions, the unshared neighbour and the hat on its next
seam. All ten are distinct by the native short-cycle geometry.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  (d : (graph D sm).Dart) (five : (graph D sm).degree d.fst = 0 + 5)
  (six : ∀ i : Index 0, (graph D sm).degree (EvenWheelIndependentHats.petal D sm d i) = 6)

abbrev rimFace (i : Fin 5) := EvenWheelIndependentHats.petal D sm d (n := 0) (-i)

def address (j : Fin 10) : Index 0 × ℕ :=
  (-⟨j.val / 2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr j.isLt⟩,4 - j.val % 2)

def owned (j : Fin 10) : EvenWheelBoundaryReading.Port (rotation D sm) d (n := 0) := by
  let i := (address j).1
  let k := (address j).2
  have t : 3 ≤ k ∧ k ≤ 4 :=
    (show ∀ j, 3 ≤ (address j).2 ∧ (address j).2 ≤ 4 by decide +kernel) j
  have e : (graph D sm).degree (EvenWheelBoundaryReading.petal (rotation D sm) d i) = 6 :=
    six i
  have b : k+1 < (graph D sm).degree (EvenWheelBoundaryReading.petal (rotation D sm) d i) := by
    rw [e]
    exact Nat.succ_lt_succ (t.2.trans_lt (by decide))
  exact ⟨i,⟨⟨k,lt_trans (Nat.lt_succ_self k) b⟩,t.1,b⟩⟩

abbrev boundary (j : Fin 10) :=
  EvenWheelBoundaryReading.boundary (rotation D sm) d (cyclic D sm) five (triangular D sm)
    (owned D sm d six j)

theorem boundary_separate : Function.Injective (boundary D sm d five six) := by
  intro i j h
  have eq := EvenWheelBoundaryReading.boundary_injective (rotation D sm) d (cyclic D sm)
    five (triangular D sm) (fun _ _ _ => triangle_facial D sm)
    (fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord D sm) h
  apply (show ∀ i j, address i = address j → i = j by decide +kernel) i j
  exact congrArg (fun t : EvenWheelBoundaryReading.Port (rotation D sm) d (n := 0) =>
    (t.1,t.2.val.val)) eq

theorem boundary_far (j : Fin 10) :
    Far d.fst (rimFace D sm d) (boundary D sm d five six j) :=
  ⟨EvenWheelBoundaryReading.boundary_ne_hub _ _ _ _ _ (owned D sm d six j),
   fun i => EvenWheelBoundaryReading.boundary_ne_petal _ _ _ _ _
     (fun _ _ _ => triangle_facial D sm) (owned D sm d six j) (-i)⟩

abbrev point (i : Fin 5) (k : ℕ) :=
  EvenWheelAttachmentReading.point (rotation D sm) d (cyclic D sm) five (triangular D sm) i k

theorem boundary_read (j : Fin 10) :
    boundary D sm d five six j = point D sm d five (address j).1 (address j).2 := rfl

theorem read (i : Fin 5) (k : Fin 6) :
    point D sm d five (-i) k.val =
      slots d.fst (rimFace D sm d) (boundary D sm d five six) i k := by
  fin_cases k
  · change EvenWheelIndependentHats.petal D sm d (n := 0) (-i + 1) = rimFace D sm d (i-1)
    rw [rimFace,neg_sub,sub_eq_neg_add]
  · exact EvenWheelBoundaryReading.around_one _ _ _ _ _ (-i)
  · change point D sm d five (-i) 2 = rimFace D sm d (i+1)
    rw [rimFace,neg_add,← sub_eq_add_neg]
    exact EvenWheelBoundaryReading.around_two _ _ _ _ _ (-i)
  · change point D sm d five (-i) 3 = boundary D sm d five six (middle i + 1)
    rw [boundary_read,(show ∀ i, address (middle i + 1) = (-i,3) by decide +kernel) i]
  · change point D sm d five (-i) 4 = boundary D sm d five six (middle i)
    rw [boundary_read,(show ∀ i, address (middle i) = (-i,4) by decide +kernel) i]
  change point D sm d five (-i) 5 = boundary D sm d five six (middle i - 1)
  rw [boundary_read,(show ∀ i, address (middle i - 1) = (-i+1,3) by decide +kernel) i]
  have seam := EvenWheelBoundaryReading.last_seam (rotation D sm) d (cyclic D sm) five
    (triangular D sm) (-i)
  have size := six (-i)
  unfold EvenWheelIndependentHats.petal at size
  rw [size] at seam
  exact seam

end
end FourColor.Augment.Local.Port.Dual.Crown.Native
