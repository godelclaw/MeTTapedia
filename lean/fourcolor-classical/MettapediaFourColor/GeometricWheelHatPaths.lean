import MettapediaFourColor.GeometricMatchedWheel
import MettapediaFourColor.RotationStarArc

/-!
# Exterior paths supplied by the actual retained hats

The complete star of a retained hat has exactly two petal neighbours.
They are consecutive across the inner facial triangle. The remaining
star interval lies outside the collapsed wheel and joins the two actual
free neighbours. Neither the hat degree nor the exterior size is bounded.
-/

namespace FourColor.GeometricWheelHatPaths

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open GeometricMatchedWheel (quotient Exterior)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Finite V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (R₀ : SimpleGraphDartRotation.Data G) (geometry : WheelGeometricDomain.Data R₀)
  {n : ℕ} (d : G.Dart)
  (degree : G.degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, G.degree
    (GeometricWheelIndependentHats.petal R₀ d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev petal := GeometricWheelIndependentHats.petal R₀ d (n := n)
abbrev hat := GeometricWheelIndependentHats.hat R₀ geometry d degree pairs profile
abbrev free (i : Index n) :=
  (GeometricMatchedWheel.free R₀ geometry d degree pairs profile i).val
abbrev point (i : Index n) (p : ℕ) := EvenWheelAttachmentReading.point
  R₀ d (geometry.cyclic) degree
  (geometry.triangular) i p

def outside : Set (V) :=
  {v | quotient R₀ geometry d degree pairs profile v ≠ none}

theorem quotient_exterior (v : Exterior R₀ d (n := n)) :
    quotient R₀ geometry d degree pairs profile v.val =
      EvenWheelJointRepair.quotient (n := n + 3)
        (GeometricMatchedWheel.hats R₀ geometry d degree pairs profile) (.inl v) := by
  let E := GeometricMatchedWheel.modelIso R₀ geometry d degree
  have back : E.symm v.val = Sum.inl v := E.symm_apply_apply (Sum.inl v)
  change EvenWheelJointRepair.quotient (GeometricMatchedWheel.hats
    R₀ geometry d degree pairs profile) (E.symm v.val) = _
  rw [back]

theorem exterior_survives (v : Exterior R₀ d (n := n))
    (kept : v ∉ GeometricMatchedWheel.hats R₀ geometry d degree pairs profile) :
    v.val ∈ outside R₀ geometry d degree pairs profile := by
  change quotient R₀ geometry d degree pairs profile v.val ≠ none
  rw [quotient_exterior, EvenWheelJointRepair.quotient_outside _ _ kept]
  exact Option.some_ne_none _

theorem outside_of_noncore (v : V)
    (not_hub : v ≠ d.fst) (not_petal : ∀ i : Index n, v ≠ petal R₀ d i)
    (not_hat : v ∉ GeometricWheelIndependentHats.retained R₀ geometry d degree pairs profile) :
    v ∈ outside R₀ geometry d degree pairs profile :=
  exterior_survives R₀ geometry d degree pairs profile ⟨v, not_hub, not_petal⟩ not_hat

theorem free_survives (i : Index n) : free R₀ geometry d degree pairs profile i ∈
    outside R₀ geometry d degree pairs profile :=
  exterior_survives R₀ geometry d degree pairs profile _
    (GeometricMatchedWheel.free_outside R₀ geometry d degree pairs profile i)

theorem outside_ne_hub (v : V)
    (live : v ∈ outside R₀ geometry d degree pairs profile) : v ≠ d.fst := by
  intro eq
  apply live
  rw [eq]
  exact GeometricMatchedWheel.quotient_hub R₀ geometry d degree pairs profile

theorem outside_ne_petal (v : V)
    (live : v ∈ outside R₀ geometry d degree pairs profile) (i : Index n) :
    v ≠ petal R₀ d i := by
  intro eq
  apply live
  rw [eq]
  exact GeometricMatchedWheel.quotient_petal R₀ geometry d degree pairs profile i

def hatBase (i : Index n) : G.Dart :=
  ⟨(hat R₀ geometry d degree pairs profile i, petal R₀ d i),
    (WheelHatReading.left_adj R₀ d
      (geometry.cyclic) degree
      (geometry.triangular)
      (GeometricWheelIndependentHats.room R₀ d pairs profile) i).symm⟩

abbrev star (i : Index n) (p : ℕ) := RotationStarArc.point
  R₀ (hatBase R₀ geometry d degree pairs profile i) p

theorem petal_point_corner (i : Index n) (p : ℕ) :
    Corner R₀ (petal R₀ d i)
      (point R₀ geometry d degree i p) (point R₀ geometry d degree i (p + 1)) :=
  RotationStarArc.corner R₀
    (EvenWheelBoundaryReading.base R₀ d
      (geometry.cyclic) degree
      (geometry.triangular) i) p

omit [Finite V] in
include geometry in
theorem minimum_degree (v : V) : 5 ≤ G.degree v := geometry.minimum_degree v

/-- At an unmarked rim edge, the free neighbour immediately precedes the
retained hat in the complete petal star. -/
theorem free_before_hat (i : Index n) (kept : i ∉ pairs) :
    Corner R₀ (petal R₀ d i)
      (free R₀ geometry d degree pairs profile i)
      (hat R₀ geometry d degree pairs profile i) := by
  let p := if i - 1 ∈ pairs then 3 else 4
  have slot : p + 1 = G.degree (petal R₀ d i) - 1 := by
    rw [profile]
    by_cases previous : i - 1 ∈ pairs <;> simp [p, kept, previous]
  change Corner R₀ (petal R₀ d i)
    (point R₀ geometry d degree i p) _
  have final := EvenWheelAttachmentReading.after R₀ d
    (geometry.cyclic) degree
    (geometry.triangular) pairs profile i
  change point R₀ geometry d degree i
    (G.degree (petal R₀ d i) - 1) =
      hat R₀ geometry d degree pairs profile i at final
  rw [← final, ← slot]
  exact petal_point_corner R₀ geometry d degree i p

/-- The same hat immediately precedes the next free neighbour at the
next petal. These are actual compatible readings of the two facial sides. -/
theorem free_after_hat (i : Index n) (kept : i ∉ pairs) :
    Corner R₀ (petal R₀ d (i + 1))
      (hat R₀ geometry d degree pairs profile i)
      (free R₀ geometry d degree pairs profile (i + 1)) := by
  have free_eq : free R₀ geometry d degree pairs profile (i + 1) =
      point R₀ geometry d degree (i + 1) 4 := by
    change EvenWheelAttachmentReading.point _ _ _ _ _ _
      (if (i + 1) - 1 ∈ pairs then 3 else 4) = _
    simp only [add_sub_cancel_right, ite_eq_right kept]
  rw [free_eq]
  exact petal_point_corner R₀ geometry d degree (i + 1) 3

theorem star_first (i : Index n) (kept : i ∉ pairs) :
    star R₀ geometry d degree pairs profile i 1 =
      free R₀ geometry d degree pairs profile i := by
  have corner := Corner.rotate R₀
    (geometry.triangular)
    (Corner.rotate R₀
      (geometry.triangular)
      (free_before_hat R₀ geometry d degree pairs profile i kept))
  have raw := congrArg (fun e : G.Dart => e.snd) corner.2.2
  change (R₀.vertexRotation
    (hatBase R₀ geometry d degree pairs profile i)).snd =
      free R₀ geometry d degree pairs profile i at raw
  simpa only [star, RotationStarArc.point, WheelNeighborhood.around, pow_one] using raw

theorem hat_closing_corner (i : Index n) (kept : i ∉ pairs) :
    Corner R₀ (hat R₀ geometry d degree pairs profile i)
      (petal R₀ d (i + 1)) (petal R₀ d i) := by
  have left := (hatBase R₀ geometry d degree pairs profile i).adj
  have rim := (EvenWheelBoundaryReading.base R₀ d
    (geometry.cyclic) degree
    (geometry.triangular) i).adj
  have right := WheelHatReading.right_adj R₀ d
    (geometry.cyclic) degree
    (geometry.triangular)
    (GeometricWheelIndependentHats.room R₀ d pairs profile) i
  rcases geometry.triangle_facial _ _ _ left rim right with
    wrong | correct
  · have eq := congrArg (fun e : G.Dart => e.snd) wrong.2.2
    change (R₀.vertexRotation
      (hatBase R₀ geometry d degree pairs profile i)).snd =
        petal R₀ d (i + 1) at eq
    have first := star_first R₀ geometry d degree pairs profile i kept
    change (R₀.vertexRotation
      (hatBase R₀ geometry d degree pairs profile i)).snd =
        free R₀ geometry d degree pairs profile i at first
    exact ((GeometricMatchedWheel.free R₀ geometry d degree pairs profile i).property.2
      (i + 1) (first.symm.trans eq)).elim
  · exact correct

theorem star_last (i : Index n) (kept : i ∉ pairs) :
    star R₀ geometry d degree pairs profile i
      (G.degree (hat R₀ geometry d degree pairs profile i) - 1) =
      petal R₀ d (i + 1) := by
  have corner := hat_closing_corner R₀ geometry d degree pairs profile i kept
  have previous := FacialStarCompletion.pow_pred R₀
    (geometry.cyclic)
    (hatBase R₀ geometry d degree pairs profile i)
  change (R₀.vertexRotation ^
    (G.degree (hat R₀ geometry d degree pairs profile i) - 1))
      (hatBase R₀ geometry d degree pairs profile i) =
        R₀.vertexRotation.symm
          (hatBase R₀ geometry d degree pairs profile i) at previous
  have closing := corner.2.2
  change R₀.vertexRotation
    ⟨(hat R₀ geometry d degree pairs profile i, petal R₀ d (i + 1)),
      corner.1⟩ = hatBase R₀ geometry d degree pairs profile i at closing
  change ((R₀.vertexRotation ^
    (G.degree (hat R₀ geometry d degree pairs profile i) - 1))
      (hatBase R₀ geometry d degree pairs profile i)).snd = _
  rw [previous, ← closing, Equiv.symm_apply_apply]

theorem star_before_last (i : Index n) (kept : i ∉ pairs) :
    star R₀ geometry d degree pairs profile i
      (G.degree (hat R₀ geometry d degree pairs profile i) - 2) =
      free R₀ geometry d degree pairs profile (i + 1) := by
  have lower := minimum_degree R₀ geometry (hat R₀ geometry d degree pairs profile i)
  have corner := Corner.rotate R₀
    (geometry.triangular)
    (free_after_hat R₀ geometry d degree pairs profile i kept)
  have last := star_last R₀ geometry d degree pairs profile i kept
  have step : R₀.vertexRotation
      (WheelNeighborhood.around R₀
        (hatBase R₀ geometry d degree pairs profile i)
        (G.degree (hat R₀ geometry d degree pairs profile i) - 2)) =
      ⟨(hat R₀ geometry d degree pairs profile i, petal R₀ d (i + 1)),
        corner.2.1⟩ := by
    rw [WheelNeighborhood.around_step]
    have index :
        G.degree (hat R₀ geometry d degree pairs profile i) - 2 + 1 =
          G.degree (hat R₀ geometry d degree pairs profile i) - 1 := by
      omega
    rw [index]
    apply SimpleGraph.Dart.ext
    exact Prod.ext (WheelNeighborhood.around_fst _ _ _) last
  have same := R₀.vertexRotation.injective (step.trans corner.2.2.symm)
  have value := congrArg (fun e : G.Dart => e.snd) same
  exact value

theorem retained_erased (v : V)
    (kept : v ∈ GeometricWheelIndependentHats.retained R₀ geometry d degree pairs profile) :
    quotient R₀ geometry d degree pairs profile v = none := by
  rcases kept with ⟨i, hi, rfl⟩
  let e : Exterior R₀ d (n := n) :=
    ⟨hat R₀ geometry d degree pairs profile i,
      WheelHatReading.hat_ne_hub _ _ _ _ _ _ i,
      fun j => WheelHatReading.hat_ne_petal _ _ _ _ _ _
        geometry.triangle_facial i j⟩
  have member : e ∈ GeometricMatchedWheel.hats R₀ geometry d degree pairs profile :=
    ⟨i, hi, rfl⟩
  change quotient R₀ geometry d degree pairs profile e.val = none
  rw [quotient_exterior, EvenWheelJointRepair.quotient_hat _ _ member]

/-- Every position strictly between the two petal ends lies outside the
entire contracted cluster, including every other retained hat. -/
theorem interior_survives (i : Index n) (kept : i ∉ pairs) (p : ℕ)
    (lower : 1 ≤ p)
    (upper : p + 1 < G.degree
      (hat R₀ geometry d degree pairs profile i)) :
    star R₀ geometry d degree pairs profile i p ∈
      outside R₀ geometry d degree pairs profile := by
  have edge := (WheelNeighborhood.around R₀
    (hatBase R₀ geometry d degree pairs profile i) p).adj
  rw [WheelNeighborhood.around_fst] at edge
  change G.Adj (hat R₀ geometry d degree pairs profile i)
    (star R₀ geometry d degree pairs profile i p) at edge
  have room := minimum_degree R₀ geometry (hat R₀ geometry d degree pairs profile i)
  apply outside_of_noncore R₀ geometry d degree pairs profile
  · intro eq
    have bad := edge.symm
    rw [eq] at bad
    exact WheelHatReading.hub_not_adj_hat _ _ _ _ _ _
      geometry.triangle_facial i bad
  · intro j eq
    have bad := edge.symm
    rw [eq] at bad
    rcases (GeometricWheelIndependentHats.petal_hat_iff R₀ geometry d degree pairs profile j i).mp
        bad with same | next
    · subst j
      have zero : star R₀ geometry d degree pairs profile i 0 =
          petal R₀ d i := rfl
      have equal := RotationStarArc.point_injective R₀
        (hatBase R₀ geometry d degree pairs profile i)
        (geometry.cyclic)
        (show p < G.degree (hat R₀ geometry d degree pairs profile i) by
          omega)
        (show 0 < G.degree (hat R₀ geometry d degree pairs profile i) by
          omega)
        (eq.trans zero.symm)
      omega
    · subst j
      have equal := RotationStarArc.point_injective R₀
        (hatBase R₀ geometry d degree pairs profile i)
        (geometry.cyclic)
        (show p < G.degree (hat R₀ geometry d degree pairs profile i) by
          omega)
        (show G.degree (hat R₀ geometry d degree pairs profile i) - 1 <
          G.degree (hat R₀ geometry d degree pairs profile i) by omega)
        (eq.trans (star_last R₀ geometry d degree pairs profile i kept).symm)
      omega
  · rintro ⟨j, kept_j, eq⟩
    change hat R₀ geometry d degree pairs profile j =
      star R₀ geometry d degree pairs profile i p at eq
    have bad : G.Adj (hat R₀ geometry d degree pairs profile i)
        (hat R₀ geometry d degree pairs profile j) := by
      rw [eq]
      exact edge
    exact GeometricWheelIndependentHats.independent R₀ geometry d degree pairs profile i j
      kept kept_j bad

/-- One actual exterior path joins the neighbouring free vertices across
every retained hat. Its length is allowed to grow with the hat degree. -/
theorem free_reachable (i : Index n) (kept : i ∉ pairs) :
    (G.induce (outside R₀ geometry d degree pairs profile)).Reachable
      ⟨free R₀ geometry d degree pairs profile i,
        free_survives R₀ geometry d degree pairs profile i⟩
      ⟨free R₀ geometry d degree pairs profile (i + 1),
        free_survives R₀ geometry d degree pairs profile (i + 1)⟩ := by
  have room := minimum_degree R₀ geometry (hat R₀ geometry d degree pairs profile i)
  have path := RotationStarArc.reachable R₀
    (geometry.triangular)
    (hatBase R₀ geometry d degree pairs profile i)
    (outside R₀ geometry d degree pairs profile) 1
    (G.degree (hat R₀ geometry d degree pairs profile i) - 2)
    (by omega) (fun p hp hq => interior_survives R₀ geometry d degree pairs profile i kept p hp
      (by omega))
  change (G.induce
    (outside R₀ geometry d degree pairs profile)).Reachable
    ⟨star R₀ geometry d degree pairs profile i 1, _⟩
    ⟨star R₀ geometry d degree pairs profile i
      (G.degree (hat R₀ geometry d degree pairs profile i) - 2),
        _⟩ at path
  simpa only [star_first R₀ geometry d degree pairs profile i kept,
    star_before_last R₀ geometry d degree pairs profile i kept] using path

end
end FourColor.GeometricWheelHatPaths
