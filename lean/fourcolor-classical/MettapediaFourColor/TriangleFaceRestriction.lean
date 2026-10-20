import FourColor.Kempe
import Mathlib.Data.Fintype.Card

/-!
# Restricting triangular facial cycles to retained darts

Each facial cycle returns after three steps. Removing an edge removes both
of its darts; the remaining facial cycles use their first return, retaining
parallel edges. Vertex labels survive every skipped internal edge. Distinct
endpoint labels then supply looplessness of the resulting map.

This constructs a plain map with precubic dual. Planarity and completeness
of the vertex-label fibres are separate obligations.
-/

namespace FourColor.TriangleFaceRestriction

open Equiv Equiv.Perm

noncomputable section

variable {D : Type*} (face : Perm D) (cube : ∀ d, face (face (face d)) = d)
  (keep : D → Prop)

def next (d : {x // keep x}) : {x // keep x} := by
  classical
  exact if h : keep (face d.val) then ⟨face d.val, h⟩ else
    if h : keep (face (face d.val)) then ⟨face (face d.val), h⟩ else d

def previous (d : {x // keep x}) : {x // keep x} := by
  classical
  exact if h : keep (face (face d.val)) then ⟨face (face d.val), h⟩ else
    if h : keep (face d.val) then ⟨face d.val, h⟩ else d

def permutation : Perm {x // keep x} where
  toFun := next face keep
  invFun := previous face keep
  left_inv d := by
    classical
    apply Subtype.ext
    by_cases first : keep (face d.val) <;> by_cases second : keep (face (face d.val)) <;>
      simp [next, previous, first, second, cube, d.property]
  right_inv d := by
    classical
    apply Subtype.ext
    by_cases first : keep (face d.val) <;> by_cases second : keep (face (face d.val)) <;>
      simp [next, previous, first, second, cube, d.property]

/-- No surviving face is longer than the original triangle. -/
theorem period_le_three (d : {x // keep x}) :
    Function.minimalPeriod (permutation face cube keep) d ≤ 3 := by
  classical
  have periodic : ∃ k : ℕ, 0 < k ∧ k ≤ 3 ∧
      ((permutation face cube keep) : {x // keep x} → {x // keep x})^[k] d = d := by
    by_cases first : keep (face d.val)
    · by_cases second : keep (face (face d.val))
      · refine ⟨3, by omega, by omega, ?_⟩
        apply Subtype.ext
        simp [permutation, next, first, second, cube, d.property, Function.iterate_succ_apply']
      · refine ⟨2, by omega, by omega, ?_⟩
        apply Subtype.ext
        simp [permutation, next, first, second, cube, d.property, Function.iterate_succ_apply']
    · by_cases second : keep (face (face d.val))
      · refine ⟨2, by omega, by omega, ?_⟩
        apply Subtype.ext
        simp [permutation, next, first, second, cube, d.property, Function.iterate_succ_apply']
      · refine ⟨1, by omega, by omega, ?_⟩
        apply Subtype.ext
        simp [permutation, next, first, second]
  obtain ⟨k, positive, bound, returns⟩ := periodic
  exact (Function.IsPeriodicPt.minimalPeriod_le positive returns).trans bound

variable (H : Hypermap D) (plain : H.Plain)
  (closed : ∀ d, keep d → keep (H.edge d))

def edge : Perm {x // keep x} where
  toFun d := ⟨H.edge d.val, closed d.val d.property⟩
  invFun d := ⟨H.edge d.val, closed d.val d.property⟩
  left_inv d := Subtype.ext (plain.edge_edge d.val)
  right_inv d := Subtype.ext (plain.edge_edge d.val)

variable (tri : ∀ d, H.face (H.face (H.face d)) = d)

def map : Hypermap {x // keep x} where
  edge := edge keep H plain closed
  node := edge keep H plain closed * (permutation H.face tri keep).symm
  face := permutation H.face tri keep
  node_face_edge := by
    apply Equiv.ext
    intro d
    change edge keep H plain closed
      ((permutation H.face tri keep).symm
        (permutation H.face tri keep (edge keep H plain closed d))) = d
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (plain.edge_edge d.val)

theorem map_edge (d : {x // keep x}) :
    ((map keep H plain closed tri).edge d).val = H.edge d.val := rfl

theorem map_plain : (map keep H plain closed tri).Plain := by
  constructor
  · intro d
    exact Subtype.ext (plain.edge_edge d.val)
  · intro d same
    exact plain.edge_ne d.val (congrArg Subtype.val same)

theorem map_dual_precubic : (map keep H plain closed tri).dual.Precubic := by
  intro d
  change Function.minimalPeriod (⇑((permutation H.face tri keep)⁻¹)) d ≤ 3
  rw [Hypermap.minimalPeriod_inv]
  exact period_le_three H.face tri keep d

/-- A node step that already survives is unchanged. This supplies the
unaltered stars outside a contracted region. -/
theorem node_step_of_kept (d : {x // keep x}) (survives : keep (H.node d.val)) :
    ((map keep H plain closed tri).node d).val = H.node d.val := by
  classical
  have before : H.face (H.face d.val) = H.edge (H.node d.val) :=
    H.face.injective ((tri d.val).trans (H.nodeK d.val).symm)
  have kept : keep (H.face (H.face d.val)) := before ▸ closed _ survives
  change H.edge (previous H.face keep d).val = H.node d.val
  simp only [previous, dite_eq_left kept]
  rw [before, plain.edge_edge]

variable {W : Type*} (label : D → W)
  (constant : ∀ d, label (H.node d) = label d)
  (removed : ∀ d, ¬ keep d → label (H.edge d) = label d)

include constant removed in
/-- All surviving node steps preserve the actual quotient labels. -/
theorem node_label (d : {x // keep x}) :
    label ((map keep H plain closed tri).node d).val = label d.val := by
  classical
  have across (x : D) : label (H.edge x) = label (H.face x) := by
    rw [← plain.node_face x]
    exact constant (H.face x)
  change label (H.edge (previous H.face keep d).val) = label d.val
  by_cases second : keep (H.face (H.face d.val))
  · simp only [previous, dite_eq_left second]
    rw [across, tri]
  · by_cases first : keep (H.face d.val)
    · simp only [previous, dite_eq_right second, dite_eq_left first]
      calc
        label (H.edge (H.face d.val)) = label (H.face (H.face d.val)) := across _
        _ = label (H.edge (H.face (H.face d.val))) := (removed _ second).symm
        _ = label d.val := by rw [across, tri]
    · simp only [previous, dite_eq_right second, dite_eq_right first]
      calc
        label (H.edge d.val) = label (H.face d.val) := across _
        _ = label (H.edge (H.face d.val)) := (removed _ first).symm
        _ = label (H.face (H.face d.val)) := across _
        _ = label (H.edge (H.face (H.face d.val))) := (removed _ second).symm
        _ = label d.val := by rw [across, tri]

include constant removed in
/-- Darts are retained only when their endpoint labels differ, so no
surviving edge can return to the same new node orbit. -/
theorem map_loopless (live : ∀ d, keep d → label d ≠ label (H.edge d)) :
    (map keep H plain closed tri).Loopless := by
  intro d cycle
  have same := congr_of_sameCycle (F := fun d : {x // keep x} => label d.val)
    (node_label keep H plain closed tri label constant removed) cycle
  exact live d.val d.property same

end
end FourColor.TriangleFaceRestriction
