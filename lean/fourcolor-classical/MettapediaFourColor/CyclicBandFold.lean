import MettapediaFourColor.CylinderRowIndices
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# A boundary-fixed fold of cyclic triangular bands

The first twice-period rows alternate between two target rows. Each
backward step advances the column once. After a full column period both
boundary rings are fixed pointwise. Every complete shorter colouring
therefore pulls back without a boundary-choice assumption.

This file establishes the band map. Native spherical replacement and
geometric occurrence are separate obligations.
-/
namespace FourColor.CyclicBandFold
open SimpleGraph

def level (p r : ℕ) : ℕ := if r ≤ 2*p then r%2 else r-2*p
def shift (p r : ℕ) : ℕ := if r ≤ 2*p then r/2 else p

theorem level_bound (k p r : ℕ) (bound : r < k+2*p+2) : level p r < k+2 := by
  have small := Nat.mod_lt r (by decide : 0 < 2)
  simp only [level]
  split_ifs <;> omega

theorem step (p r : ℕ) :
    (level p (r+1) = level p r+1 ∧ shift p (r+1) = shift p r) ∨
    (level p r = level p (r+1)+1 ∧ shift p (r+1) = shift p r+1) := by
  have rem := Nat.mod_lt r (by decide : 0 < 2)
  have remNext := Nat.mod_lt (r+1) (by decide : 0 < 2)
  simp only [level,shift]
  split_ifs <;> omega

@[simp] theorem level_zero (p : ℕ) : level p 0 = 0 := by simp [level]
@[simp] theorem shift_zero (p : ℕ) : shift p 0 = 0 := by simp [shift]

theorem level_last (k p : ℕ) : level p (k+2*p+1) = k+1 := by
  simp only [level,show ¬k+2*p+1 ≤ 2*p by omega,ite_false]
  omega

theorem shift_last (k p : ℕ) : shift p (k+2*p+1) = p := by
  simp [shift,show ¬k+2*p+1 ≤ 2*p by omega]

variable {I : Type*} (c : Equiv.Perm I)

abbrev Vertex (k : ℕ) (I : Type*) := Fin (k+2) × I

def column (p r : ℕ) (i : I) : I := (c^[shift p r]) i

theorem column_next (p r : ℕ) (i : I) : column c p r (c i) = c (column c p r i) := by
  exact (Function.iterate_succ_apply c (shift p r) i).symm.trans
    (Function.iterate_succ_apply' c (shift p r) i)

def row (k p : ℕ) (r : Fin (k+2*p+2)) : Fin (k+2) :=
  ⟨level p r.val,level_bound k p r.val r.isLt⟩

def map (k p : ℕ) (v : Vertex (k+2*p) I) : Vertex k I :=
  (row k p v.1,column c p v.1.val v.2)

def rel (k : ℕ) (v w : Vertex k I) : Prop :=
  (v.1 = w.1 ∧ w.2 = c v.2) ∨
    (v.1.val+1 = w.1.val ∧ (w.2 = v.2 ∨ v.2 = c w.2))

def graph (k : ℕ) : SimpleGraph (Vertex k I) := SimpleGraph.fromRel (rel c k)

theorem rel_distinct (noFixed : ∀ i, c i ≠ i) {k : ℕ} {v w : Vertex k I}
    (edge : rel c k v w) : v ≠ w := by
  intro same
  subst w
  rcases edge with ⟨_, same⟩ | ⟨impossible, _⟩
  · exact noFixed v.2 same.symm
  · omega

theorem mapped_rel (k p : ℕ) {v w : Vertex (k+2*p) I} (edge : rel c (k+2*p) v w) :
    rel c k (map c k p v) (map c k p w) ∨ rel c k (map c k p w) (map c k p v) := by
  rcases v with ⟨r, i⟩
  rcases w with ⟨s, j⟩
  simp only [rel] at edge
  rcases edge with ⟨same, next⟩ | ⟨next, columns⟩
  · subst s
    subst j
    exact Or.inl (Or.inl ⟨rfl,column_next c p r.val i⟩)
  · have step := step p r.val
    rw [next] at step
    rcases step with ⟨up,same⟩ | ⟨down,advance⟩
    · have equal (a : I) : column c p s.val a = column c p r.val a := by
        simp only [column,same]
      refine Or.inl (Or.inr ⟨up.symm,?_⟩)
      rcases columns with same | same
      · left
        change column c p s.val j = column c p r.val i
        rw [same,equal]
      · right
        change column c p r.val i = c (column c p s.val j)
        rw [equal,same,column_next]
    · have equal (a : I) : column c p s.val a = c (column c p r.val a) := by
        simp only [column,advance,Function.iterate_succ_apply']
      refine Or.inr (Or.inr ⟨down.symm,?_⟩)
      rcases columns with same | same
      · right
        change column c p s.val j = c (column c p r.val i)
        rw [same,equal]
      · left
        change column c p r.val i = column c p s.val j
        rw [equal,same,column_next]

def hom (noFixed : ∀ i, c i ≠ i) (k p : ℕ) : graph c (k+2*p) →g graph c k where
  toFun := map c k p
  map_rel' := by
    intro v w edge
    rcases edge with ⟨_,edge | edge⟩
    · rcases mapped_rel c k p edge with h | h
      · exact ⟨rel_distinct c noFixed h,Or.inl h⟩
      · exact ⟨(rel_distinct c noFixed h).symm,Or.inr h⟩
    · rcases mapped_rel c k p edge with h | h
      · exact ⟨(rel_distinct c noFixed h).symm,Or.inr h⟩
      · exact ⟨rel_distinct c noFixed h,Or.inl h⟩

theorem first_fixed (k p : ℕ) (i : I) : map c k p (0,i) = (0,i) := by
  simp [map,row,column]

theorem last_fixed (k p : ℕ) (period : ∀ i, (c^[p]) i = i) (i : I) :
    map c k p (Fin.last (k+2*p+1),i) = (Fin.last (k+1),i) := by
  apply Prod.ext
  · apply Fin.ext
    exact level_last k p
  · simpa only [map,column,Fin.val_last,shift_last] using period i

theorem last_image (k p : ℕ) (i : I) :
    map c k p (Fin.last (k+2*p+1),i) = (Fin.last (k+1),(c^[p]) i) := by
  apply Prod.ext
  · apply Fin.ext
    exact level_last k p
  · simp only [map,column,Fin.val_last,shift_last]

def colouring {α : Type*} (noFixed : ∀ i, c i ≠ i) (k p : ℕ)
    (C : (graph c k).Coloring α) : (graph c (k+2*p)).Coloring α :=
  .mk (fun v => C (map c k p v)) (fun edge => C.valid ((hom c noFixed k p).map_adj edge))

end FourColor.CyclicBandFold
