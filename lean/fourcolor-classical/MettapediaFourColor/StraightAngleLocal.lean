import MettapediaFourColor.StraightAngleStage
import MettapediaFourColor.StraightAngleSparse
import MettapediaFourColor.StraightHexTurnTiled

/-!
# Reading two geometric repairs from degree words
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def Thin (x : Word) :=
  ∀ n : ℕ, x.1 = n + 5 →
    (7 ≤ x.1 → tops (n := n) (rowOf x) = 0) ∧
    (x.1 ≤ 6 → x.1 ≤ 3 + tops (n := n) (rowOf x))

def Tiled (x : Word) :=
  (x.1 = 5 → ∃ j : Index 0, ∀ i, rowOf x i = 5 ↔ i = j ∨ i = j + 1) ∧
    (x.1 ≠ 5 → ∀ n, x.1 = n + 5 → ∀ i : Index n, rowOf x i = 5 ∨ rowOf x (i+1) = 5)

include geo

theorem thin_colourable (ok : ∀ d, Thin (raw R d)) : G.Colorable 4 := by
  let _ := Fintype.ofFinite W
  have bound (x : W) : (7 ≤ G.degree x → largeDegree G x = 0) ∧
      (G.degree x ≤ 6 → G.degree x ≤ 3 + largeDegree G x) := by
    have := geo.minimum_degree x
    obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
    let d : G.Dart := ⟨(x,y),e⟩
    have num : G.degree d.fst = G.degree x - 5 + 5 := (Nat.sub_add_cancel this).symm
    have h := ok d _ num
    rw [raw_row geo d num,read_tops geo d num] at h
    exact h
  apply sparse geo _ (fun x => (bound x).2)
  intro x big touch
  exact Nat.ne_of_gt (large_iff.mpr touch) ((bound x).1 big)

variable (ok : ∀ d, Tiled (raw R d))
include ok

theorem triples : HexTurn.Triples G (fun x => G.degree x = 5) := by
  let _ := Fintype.ofFinite W
  intro x five
  obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
  let d : G.Dart := ⟨(x,y),e⟩
  have deg : G.degree d.fst = 0 + 5 := five
  obtain ⟨j,h⟩ := (ok d).1 five
  rw [raw_row geo d deg] at h
  simp only [rowTier,(tier_of (geo.minimum_degree _)).1] at h
  refine ⟨_,_,places_adj geo d deg j,fun w => ?_⟩
  constructor
  · rintro ⟨xw,f⟩
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 0+5) deg xw
    have eq : places R d (-i : Index 0) = w := by rw [places,neg_neg]; exact hi
    rw [← eq] at f ⊢
    exact ((h (-i)).mp f).imp (congrArg _) (congrArg _)
  rintro (rfl|rfl)
  · exact ⟨petal_adjacent R d _,(h _).mpr (.inl rfl)⟩
  exact ⟨petal_adjacent R d _,(h _).mpr (.inr rfl)⟩

theorem every : HexTurn.Covered G (fun x => G.degree x = 5) := by
  let _ := Fintype.ofFinite W
  intro x y z xy yz zx
  by_cases f : G.degree x = 5
  · exact .inl f
  right
  let d : G.Dart := ⟨(x,y),xy⟩
  let n := G.degree x - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree x)).symm
  have h := (ok d).2 f n deg
  rw [raw_row geo d deg] at h
  simp only [rowTier,(tier_of (geo.minimum_degree _)).1] at h
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) deg zx.symm
  have edge := petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial
  have first : petal R d (0 : Index n) = y := rfl
  change petal R d i = z at hi
  rw [← first,← hi] at yz ⊢
  rcases (edge 0 i).mp yz with t|t
  · subst i
    have a := h (0-1)
    rw [sub_add_cancel] at a
    rw [places,places,show -(0 : Index n) = 0 by abel,
      show -((0 : Index n) - 1) = 0+1 by abel] at a
    exact a.symm
  have b : i = -1 := by rw [eq_neg_iff_add_eq_zero]; exact t.symm
  rw [b]
  have a := h 0
  rw [places,places,show -(0 : Index n) = 0 by abel,
    show -((0 : Index n) + 1) = -1 by abel] at a
  exact a

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
