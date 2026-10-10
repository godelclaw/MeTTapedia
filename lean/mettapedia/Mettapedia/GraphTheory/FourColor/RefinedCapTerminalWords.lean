import Mettapedia.GraphTheory.FourColor.RefinedCapExteriorColouring
import Mettapedia.GraphTheory.FourColor.TwoExceptionalPortRow

/-!
# Joint original cap words for a phase-shortened belt

The northern attachment is fixed at segment zero. A phase chooses the
southern attachment by the original segment reversal. Both exceptional
ports are retained together, and changing a cap seed can select either
nonred first colour without changing the required relation to the second.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapTerminalWords

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltExterior RefinedCapExteriorColouring RefinedCapLayerColouring
open GoertzelV24OpenTangleComposition ZigzagRing TwoExceptionalPortRow
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} [NeZero k]

/-- Either first colour can be chosen while retaining the cap's joint pair. -/
theorem choose_first (t r : ℕ) (x : Color) (hx : NonRed x) :
    ∃ seed : Color, NonRed seed ∧ (RefinedCapColouring.colours t seed r).1 = x := by
  have first := (RefinedCapColouring.colours_nonRed t r blue (Or.inl rfl)).1
  by_cases same : (RefinedCapColouring.colours t blue r).1 = x
  · exact ⟨blue,Or.inl rfl,same⟩
  · refine ⟨purple,Or.inr rfl,?_⟩
    have toggled := congrArg Prod.fst (RefinedCapColouring.colours_toggle t r blue)
    rw [show red+blue = purple by decide] at toggled
    rw [toggled]
    rcases first with h | h <;> rcases hx with h' | h' <;>
      simp_all [NonRed]

omit [NeZero k] in
theorem column_eq (c : Fin (5*k)) (i : Fin 5) (s : Fin k) :
    column c = (i,s) ↔ c = finProdFinEquiv (i,s) := by
  constructor
  · intro h
    simpa only [column,Equiv.apply_symm_apply] using congrArg finProdFinEquiv h
  · intro h
    rw [h]
    exact Equiv.symm_apply_apply _ _

theorem index_zero (p : Fin k) :
    finProdFinEquiv ((0 : Fin 5),p) = (p.val : Fin (5*k)) := by
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mod_eq_of_lt (show p.val < 5*k by omega)]

theorem index_one_zero :
    finProdFinEquiv ((1 : Fin 5),(0 : Fin k)) = (k : Fin (5*k)) := by
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mod_eq_of_lt (show k < 5*k by have := NeZero.pos k; omega)]

theorem index_last (p : Fin k) :
    finProdFinEquiv ((-(1 : Fin 5)),p) = -(k : Fin (5*k))+(p.val : Fin (5*k)) := by
  apply Fin.ext
  have hk := NeZero.pos k
  simp [finProdFinEquiv, Fin.add_def, Fin.neg_def,
    Nat.mod_eq_of_lt (show k < 5*k by omega),
    Nat.mod_eq_of_lt (show p.val < 5*k by omega)]
  rw [Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  omega

theorem north_first (i : Fin (5*k)) :
    (column (-i)).1.val = 0 ∧ (column (-i)).2 = 0 ↔ i = 0 := by
  have pair : ((column (-i)).1.val = 0 ∧ (column (-i)).2 = 0) ↔
      column (-i) = ((0 : Fin 5),(0 : Fin k)) := by
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_zero]
  rw [pair,column_eq,index_zero]
  simp

theorem north_second (i : Fin (5*k)) :
    (column (-i)).1.val = 1 ∧ (column (-i)).2 = 0 ↔ i = -(k : Fin (5*k)) := by
  have pair : ((column (-i)).1.val = 1 ∧ (column (-i)).2 = 0) ↔
      column (-i) = ((1 : Fin 5),(0 : Fin k)) := by
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_one]
  rw [pair,column_eq,index_one_zero]
  constructor <;> intro h
  · simpa using congrArg Neg.neg h
  · rw [h,neg_neg]

theorem cast_k_ne_zero : (k : Fin (5*k)) ≠ 0 := by
  intro h
  have value := congrArg Fin.val h
  change k%(5*k) = 0 at value
  rw [Nat.mod_eq_of_lt (by have := NeZero.pos k; omega)] at value
  have := NeZero.pos k
  omega

theorem south_first (p : Fin k) (i : Fin (5*k)) :
    (-(column (-i-(k : Fin (5*k)))).1).val = 0 ∧
      Cell.reverse (column (-i-(k : Fin (5*k)))).2 = Cell.reverse p ↔
      i = -(k : Fin (5*k))-(p.val : Fin (5*k)) := by
  have pair : ((-(column (-i-(k : Fin (5*k)))).1).val = 0 ∧
      Cell.reverse (column (-i-(k : Fin (5*k)))).2 = Cell.reverse p) ↔
      column (-i-(k : Fin (5*k))) = ((0 : Fin 5),p) := by
    constructor
    · rintro ⟨panel,segment⟩
      apply Prod.ext
      · have h : -(column (-i-(k : Fin (5*k)))).1 = 0 := Fin.ext panel
        simpa using congrArg Neg.neg h
      · simpa using congrArg Cell.reverse segment
    · intro h
      rw [h]
      simp
  rw [pair,column_eq,index_zero]
  constructor <;> intro h
  · calc
      i = -((-i-(k : Fin (5*k)))+(k : Fin (5*k))) := by abel
      _ = -((p.val : Fin (5*k))+(k : Fin (5*k))) := by rw [h]
      _ = -(k : Fin (5*k))-(p.val : Fin (5*k)) := by abel
  · rw [h]
    abel

theorem south_second (p : Fin k) (i : Fin (5*k)) :
    (-(column (-i-(k : Fin (5*k)))).1).val = 1 ∧
      Cell.reverse (column (-i-(k : Fin (5*k)))).2 = Cell.reverse p ↔
      i = -(p.val : Fin (5*k)) := by
  have pair : ((-(column (-i-(k : Fin (5*k)))).1).val = 1 ∧
      Cell.reverse (column (-i-(k : Fin (5*k)))).2 = Cell.reverse p) ↔
      column (-i-(k : Fin (5*k))) = ((-(1 : Fin 5)),p) := by
    constructor
    · rintro ⟨panel,segment⟩
      apply Prod.ext
      · have h : -(column (-i-(k : Fin (5*k)))).1 = 1 := Fin.ext panel
        simpa using congrArg Neg.neg h
      · simpa using congrArg Cell.reverse segment
    · intro h
      rw [h]
      simp
  rw [pair,column_eq,index_last]
  constructor <;> intro h
  · calc
      i = -((-i-(k : Fin (5*k)))+(k : Fin (5*k))) := by abel
      _ = -((-(k : Fin (5*k))+(p.val : Fin (5*k)))+(k : Fin (5*k))) := by rw [h]
      _ = -(p.val : Fin (5*k)) := by abel
  · rw [h]
    abel

def word (first second : Color) (i : Fin (5*k)) : Color :=
  if i = 0 then first else if i = -(k : Fin (5*k)) then second else red

section Actual
variable (S : CompleteSlab k) (rotation : S.RotationCompatible)
  (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)

theorem north_word (ts : Fin k) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs) :
    (fun i => (actualExterior S rotation input 0 ts.val cn cs hn hs).color
      (S.outsidePort (.inl i)).1) =
      word (RefinedCapColouring.colours 0 cn (k-1)).1
        (RefinedCapColouring.colours 0 cn (k-1)).2 := by
  funext i
  have read := actual_left_word S rotation input (0 : Fin k) ts cn cs hn hs i
  simp only [Fin.val_zero] at read
  rw [read]
  simp only [north_first,north_second,word]

theorem south_word (p : Fin k) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs) :
    (fun i => (actualExterior S rotation input 0 (Cell.reverse p).val cn cs hn hs).color
      (S.outsidePort (.inr i)).1) =
      rotate (5*k) (word (RefinedCapColouring.colours (Cell.reverse p).val cs (k-1)).2
        (RefinedCapColouring.colours (Cell.reverse p).val cs (k-1)).1)
        (p.val : Fin (5*k)) := by
  funext i
  have read := actual_right_word S rotation input (0 : Fin k) (Cell.reverse p) cn cs hn hs i
  simp only [Fin.val_zero] at read
  rw [read]
  simp only [south_first,south_second,rotate,word]
  have zero : i+(p.val : Fin (5*k)) = 0 ↔ i = -(p.val : Fin (5*k)) := by
    exact add_eq_zero_iff_eq_neg
  have special : i+(p.val : Fin (5*k)) = -(k : Fin (5*k)) ↔
      i = -(k : Fin (5*k))-(p.val : Fin (5*k)) := by
    exact eq_sub_iff_add_eq.symm
  simp only [zero,special]
  split_ifs with h h' <;> try rfl
  exfalso
  apply cast_k_ne_zero (k := k)
  have same : -(k : Fin (5*k)) = 0 := by
    calc
      -(k : Fin (5*k)) = i+(p.val : Fin (5*k)) := by rw [h]; abel
      _ = 0 := by rw [h']; abel
  simpa using congrArg Neg.neg same

end Actual

end
end Mettapedia.GraphTheory.FourColor.RefinedCapTerminalWords
