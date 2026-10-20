import MettapediaFourColor.EvenWheelDartCarrier
import MettapediaFourColor.RotationStarArc

/-!
# Exterior paths supplied by the actual retained hats

The complete star of a retained hat has exactly two petal neighbours.
They are consecutive across the inner facial triangle. The remaining
star interval lies outside the collapsed wheel and joins the two actual
free neighbours. Neither the hat degree nor the exterior size is bounded.
-/

namespace FourColor.EvenWheelHatPaths

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (quotient Exterior)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev petal := EvenWheelIndependentHats.petal original minimal d (n := n)
abbrev hat := EvenWheelIndependentHats.hat original minimal d degree pairs profile
abbrev free (i : Index n) :=
  (EvenWheelNativeRepair.free original minimal d degree pairs profile i).val
abbrev point (i : Index n) (p : ℕ) := EvenWheelAttachmentReading.point
  (rotation original minimal) d (MinimalExceptionalEmbedding.cyclic original minimal) degree
  (MinimalExceptionalEmbedding.triangular original minimal) i p

def outside : Set (OrbitFace original.toRotationSystem) :=
  {v | quotient original minimal d degree pairs profile v ≠ none}

theorem quotient_exterior (v : Exterior original minimal d (n := n)) :
    quotient original minimal d degree pairs profile v.val =
      EvenWheelJointRepair.quotient (n := n + 3)
        (EvenWheelNativeRepair.hats original minimal d degree pairs profile) (.inl v) := by
  let E := EvenWheelNativeRepair.modelIso original minimal d degree
  have back : E.symm v.val = Sum.inl v := E.symm_apply_apply (Sum.inl v)
  change EvenWheelJointRepair.quotient (EvenWheelNativeRepair.hats
    original minimal d degree pairs profile) (E.symm v.val) = _
  rw [back]

theorem exterior_survives (v : Exterior original minimal d (n := n))
    (kept : v ∉ EvenWheelNativeRepair.hats original minimal d degree pairs profile) :
    v.val ∈ outside original minimal d degree pairs profile := by
  change quotient original minimal d degree pairs profile v.val ≠ none
  rw [quotient_exterior, EvenWheelJointRepair.quotient_outside _ _ kept]
  exact Option.some_ne_none _

theorem outside_of_noncore (v : OrbitFace original.toRotationSystem)
    (not_hub : v ≠ d.fst) (not_petal : ∀ i : Index n, v ≠ petal original minimal d i)
    (not_hat : v ∉ EvenWheelIndependentHats.retained original minimal d degree pairs profile) :
    v ∈ outside original minimal d degree pairs profile :=
  exterior_survives original minimal d degree pairs profile ⟨v, not_hub, not_petal⟩ not_hat

theorem free_survives (i : Index n) : free original minimal d degree pairs profile i ∈
    outside original minimal d degree pairs profile :=
  exterior_survives original minimal d degree pairs profile _
    (EvenWheelNativeRepair.free_outside original minimal d degree pairs profile i)

theorem outside_ne_hub (v : OrbitFace original.toRotationSystem)
    (live : v ∈ outside original minimal d degree pairs profile) : v ≠ d.fst := by
  intro eq
  apply live
  rw [eq]
  exact EvenWheelDartCarrier.quotient_hub original minimal d degree pairs profile

theorem outside_ne_petal (v : OrbitFace original.toRotationSystem)
    (live : v ∈ outside original minimal d degree pairs profile) (i : Index n) :
    v ≠ petal original minimal d i := by
  intro eq
  apply live
  rw [eq]
  exact EvenWheelDartCarrier.quotient_petal original minimal d degree pairs profile i

def hatBase (i : Index n) : (graph original minimal).Dart :=
  ⟨(hat original minimal d degree pairs profile i, petal original minimal d i),
    (WheelHatReading.left_adj (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree
      (MinimalExceptionalEmbedding.triangular original minimal)
      (EvenWheelIndependentHats.room original minimal d pairs profile) i).symm⟩

abbrev star (i : Index n) (p : ℕ) := RotationStarArc.point
  (rotation original minimal) (hatBase original minimal d degree pairs profile i) p

theorem petal_point_corner (i : Index n) (p : ℕ) :
    Corner (rotation original minimal) (petal original minimal d i)
      (point original minimal d degree i p) (point original minimal d degree i (p + 1)) :=
  RotationStarArc.corner (rotation original minimal)
    (EvenWheelBoundaryReading.base (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree
      (MinimalExceptionalEmbedding.triangular original minimal) i) p

theorem minimum_degree (v : OrbitFace original.toRotationSystem) :
    5 ≤ (graph original minimal).degree v := by
  rw [InducedFiveCycleFilling.dual_degree original minimal v]
  have lower := GoertzelV24MinimalFaceSize.orbitFaceMinimumFive_of_vertexMinimalTaitCounterexample
    original minimal v
  rw [GoertzelV24OrbitFaceTwoSided.orbitFaceBoundarySimple_of_twoSided
    original.toRotationSystem minimal.facesTwoSided v] at lower
  exact lower

/-- At an unmarked rim edge, the free neighbour immediately precedes the
retained hat in the complete petal star. -/
theorem free_before_hat (i : Index n) (kept : i ∉ pairs) :
    Corner (rotation original minimal) (petal original minimal d i)
      (free original minimal d degree pairs profile i)
      (hat original minimal d degree pairs profile i) := by
  let p := if i - 1 ∈ pairs then 3 else 4
  have slot : p + 1 = (graph original minimal).degree (petal original minimal d i) - 1 := by
    rw [profile]
    by_cases previous : i - 1 ∈ pairs <;> simp [p, kept, previous]
  change Corner (rotation original minimal) (petal original minimal d i)
    (point original minimal d degree i p) _
  have final := EvenWheelAttachmentReading.after (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) pairs profile i
  change point original minimal d degree i
    ((graph original minimal).degree (petal original minimal d i) - 1) =
      hat original minimal d degree pairs profile i at final
  rw [← final, ← slot]
  exact petal_point_corner original minimal d degree i p

/-- The same hat immediately precedes the next free neighbour at the
next petal. These are actual compatible readings of the two facial sides. -/
theorem free_after_hat (i : Index n) (kept : i ∉ pairs) :
    Corner (rotation original minimal) (petal original minimal d (i + 1))
      (hat original minimal d degree pairs profile i)
      (free original minimal d degree pairs profile (i + 1)) := by
  have free_eq : free original minimal d degree pairs profile (i + 1) =
      point original minimal d degree (i + 1) 4 := by
    change EvenWheelAttachmentReading.point _ _ _ _ _ _
      (if (i + 1) - 1 ∈ pairs then 3 else 4) = _
    simp only [add_sub_cancel_right, ite_eq_right kept]
  rw [free_eq]
  exact petal_point_corner original minimal d degree (i + 1) 3

theorem star_first (i : Index n) (kept : i ∉ pairs) :
    star original minimal d degree pairs profile i 1 =
      free original minimal d degree pairs profile i := by
  have corner := Corner.rotate (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (Corner.rotate (rotation original minimal)
      (MinimalExceptionalEmbedding.triangular original minimal)
      (free_before_hat original minimal d degree pairs profile i kept))
  have raw := congrArg (fun e : (graph original minimal).Dart => e.snd) corner.2.2
  change ((rotation original minimal).vertexRotation
    (hatBase original minimal d degree pairs profile i)).snd =
      free original minimal d degree pairs profile i at raw
  simpa only [star, RotationStarArc.point, WheelNeighborhood.around, pow_one] using raw

theorem hat_closing_corner (i : Index n) (kept : i ∉ pairs) :
    Corner (rotation original minimal) (hat original minimal d degree pairs profile i)
      (petal original minimal d (i + 1)) (petal original minimal d i) := by
  have left := (hatBase original minimal d degree pairs profile i).adj
  have rim := (EvenWheelBoundaryReading.base (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) i).adj
  have right := WheelHatReading.right_adj (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal)
    (EvenWheelIndependentHats.room original minimal d pairs profile) i
  rcases MinimalExceptionalEmbedding.triangle_facial original minimal left rim right with
    wrong | correct
  · have eq := congrArg (fun e : (graph original minimal).Dart => e.snd) wrong.2.2
    change ((rotation original minimal).vertexRotation
      (hatBase original minimal d degree pairs profile i)).snd =
        petal original minimal d (i + 1) at eq
    have first := star_first original minimal d degree pairs profile i kept
    change ((rotation original minimal).vertexRotation
      (hatBase original minimal d degree pairs profile i)).snd =
        free original minimal d degree pairs profile i at first
    exact ((EvenWheelNativeRepair.free original minimal d degree pairs profile i).property.2
      (i + 1) (first.symm.trans eq)).elim
  · exact correct

theorem star_last (i : Index n) (kept : i ∉ pairs) :
    star original minimal d degree pairs profile i
      ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 1) =
      petal original minimal d (i + 1) := by
  have corner := hat_closing_corner original minimal d degree pairs profile i kept
  have previous := FacialStarCompletion.pow_pred (rotation original minimal)
    (MinimalExceptionalEmbedding.cyclic original minimal)
    (hatBase original minimal d degree pairs profile i)
  change ((rotation original minimal).vertexRotation ^
    ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 1))
      (hatBase original minimal d degree pairs profile i) =
        (rotation original minimal).vertexRotation.symm
          (hatBase original minimal d degree pairs profile i) at previous
  have closing := corner.2.2
  change (rotation original minimal).vertexRotation
    ⟨(hat original minimal d degree pairs profile i, petal original minimal d (i + 1)),
      corner.1⟩ = hatBase original minimal d degree pairs profile i at closing
  change (((rotation original minimal).vertexRotation ^
    ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 1))
      (hatBase original minimal d degree pairs profile i)).snd = _
  rw [previous, ← closing, Equiv.symm_apply_apply]

theorem star_before_last (i : Index n) (kept : i ∉ pairs) :
    star original minimal d degree pairs profile i
      ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 2) =
      free original minimal d degree pairs profile (i + 1) := by
  have lower := minimum_degree original minimal (hat original minimal d degree pairs profile i)
  have corner := Corner.rotate (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (free_after_hat original minimal d degree pairs profile i kept)
  have last := star_last original minimal d degree pairs profile i kept
  have step : (rotation original minimal).vertexRotation
      (WheelNeighborhood.around (rotation original minimal)
        (hatBase original minimal d degree pairs profile i)
        ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 2)) =
      ⟨(hat original minimal d degree pairs profile i, petal original minimal d (i + 1)),
        corner.2.1⟩ := by
    rw [WheelNeighborhood.around_step]
    have index :
        (graph original minimal).degree (hat original minimal d degree pairs profile i) - 2 + 1 =
          (graph original minimal).degree (hat original minimal d degree pairs profile i) - 1 := by
      omega
    rw [index]
    apply SimpleGraph.Dart.ext
    exact Prod.ext (WheelNeighborhood.around_fst _ _ _) last
  have same := (rotation original minimal).vertexRotation.injective (step.trans corner.2.2.symm)
  have value := congrArg (fun e : (graph original minimal).Dart => e.snd) same
  exact value

theorem retained_erased (v : OrbitFace original.toRotationSystem)
    (kept : v ∈ EvenWheelIndependentHats.retained original minimal d degree pairs profile) :
    quotient original minimal d degree pairs profile v = none := by
  rcases kept with ⟨i, hi, rfl⟩
  let e : Exterior original minimal d (n := n) :=
    ⟨hat original minimal d degree pairs profile i,
      WheelHatReading.hat_ne_hub _ _ _ _ _ _ i,
      fun j => WheelHatReading.hat_ne_petal _ _ _ _ _ _
        (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal) i j⟩
  have member : e ∈ EvenWheelNativeRepair.hats original minimal d degree pairs profile :=
    ⟨i, hi, rfl⟩
  change quotient original minimal d degree pairs profile e.val = none
  rw [quotient_exterior, EvenWheelJointRepair.quotient_hat _ _ member]

/-- Every position strictly between the two petal ends lies outside the
entire contracted cluster, including every other retained hat. -/
theorem interior_survives (i : Index n) (kept : i ∉ pairs) (p : ℕ)
    (lower : 1 ≤ p)
    (upper : p + 1 < (graph original minimal).degree
      (hat original minimal d degree pairs profile i)) :
    star original minimal d degree pairs profile i p ∈
      outside original minimal d degree pairs profile := by
  have edge := (WheelNeighborhood.around (rotation original minimal)
    (hatBase original minimal d degree pairs profile i) p).adj
  rw [WheelNeighborhood.around_fst] at edge
  change (graph original minimal).Adj (hat original minimal d degree pairs profile i)
    (star original minimal d degree pairs profile i p) at edge
  have room := minimum_degree original minimal (hat original minimal d degree pairs profile i)
  apply outside_of_noncore original minimal d degree pairs profile
  · intro eq
    have bad := edge.symm
    rw [eq] at bad
    exact WheelHatReading.hub_not_adj_hat _ _ _ _ _ _
      (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal) i bad
  · intro j eq
    have bad := edge.symm
    rw [eq] at bad
    rcases (EvenWheelIndependentHats.petal_hat_iff original minimal d degree pairs profile j i).mp
        bad with same | next
    · subst j
      have zero : star original minimal d degree pairs profile i 0 =
          petal original minimal d i := rfl
      have equal := RotationStarArc.point_injective (rotation original minimal)
        (hatBase original minimal d degree pairs profile i)
        (MinimalExceptionalEmbedding.cyclic original minimal)
        (show p < (graph original minimal).degree (hat original minimal d degree pairs profile i) by
          omega)
        (show 0 < (graph original minimal).degree (hat original minimal d degree pairs profile i) by
          omega)
        (eq.trans zero.symm)
      omega
    · subst j
      have equal := RotationStarArc.point_injective (rotation original minimal)
        (hatBase original minimal d degree pairs profile i)
        (MinimalExceptionalEmbedding.cyclic original minimal)
        (show p < (graph original minimal).degree (hat original minimal d degree pairs profile i) by
          omega)
        (show (graph original minimal).degree (hat original minimal d degree pairs profile i) - 1 <
          (graph original minimal).degree (hat original minimal d degree pairs profile i) by omega)
        (eq.trans (star_last original minimal d degree pairs profile i kept).symm)
      omega
  · rintro ⟨j, kept_j, eq⟩
    change hat original minimal d degree pairs profile j =
      star original minimal d degree pairs profile i p at eq
    have bad : (graph original minimal).Adj (hat original minimal d degree pairs profile i)
        (hat original minimal d degree pairs profile j) := by
      rw [eq]
      exact edge
    exact EvenWheelIndependentHats.independent original minimal d degree pairs profile i j
      kept kept_j bad

/-- One actual exterior path joins the neighbouring free vertices across
every retained hat. Its length is allowed to grow with the hat degree. -/
theorem free_reachable (i : Index n) (kept : i ∉ pairs) :
    ((graph original minimal).induce (outside original minimal d degree pairs profile)).Reachable
      ⟨free original minimal d degree pairs profile i,
        free_survives original minimal d degree pairs profile i⟩
      ⟨free original minimal d degree pairs profile (i + 1),
        free_survives original minimal d degree pairs profile (i + 1)⟩ := by
  have room := minimum_degree original minimal (hat original minimal d degree pairs profile i)
  have path := RotationStarArc.reachable (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (hatBase original minimal d degree pairs profile i)
    (outside original minimal d degree pairs profile) 1
    ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 2)
    (by omega) (fun p hp hq => interior_survives original minimal d degree pairs profile i kept p hp
      (by omega))
  change ((graph original minimal).induce
    (outside original minimal d degree pairs profile)).Reachable
    ⟨star original minimal d degree pairs profile i 1, _⟩
    ⟨star original minimal d degree pairs profile i
      ((graph original minimal).degree (hat original minimal d degree pairs profile i) - 2),
        _⟩ at path
  simpa only [star_first original minimal d degree pairs profile i kept,
    star_before_last original minimal d degree pairs profile i kept] using path

end
end FourColor.EvenWheelHatPaths
