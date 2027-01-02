import MettapediaFourColor.LocalPortMinorityBits

/-!
# One row per rim with initial colour zero

Use one block of bits per coordinate. Only the sites after the origin
need bits. Toggling any chosen coordinates acts by an involution on
the rows and by the corresponding shifts on columns.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

abbrev Row (r : ℕ) := Fin (2 ^ (r+r))
abbrev Pos (r : ℕ) := Fin (r+1)
variable {r : ℕ}

def fstBit (x : Row r) (j : Fin r) := x.val.testBit j.val
def sndBit (x : Row r) (j : Fin r) := x.val.testBit (r + j.val)
def bin (b : Bool) : F2 := if b then 1 else 0
def entry (x : Row r) (j : Fin r) : Ink := (bin (fstBit x j),bin (sndBit x j))
def row (x : Row r) : Word (r+1) := Fin.cons 0 (entry x)

theorem origin (x : Row r) : row x 0 = 0 := rfl
theorem after (x : Row r) (i : Fin r) : row x i.succ = entry x i := by
  simp [row]

theorem bijective (r : ℕ) : Function.Bijective (entry (r := r)) := by
  have inj : Function.Injective bin := by
    intro x y
    exact (show ∀ x y, bin x = bin y → x = y by decide +kernel) x y
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < r
    · exact inj (congrArg Prod.fst (congrFun eq ⟨i,h⟩))
    by_cases h' : i < r+r
    · have e := inj (congrArg Prod.snd (congrFun eq ⟨i-r,by omega⟩))
      simpa only [entry,sndBit, Nat.add_sub_of_le (le_of_not_gt h)] using e
    have le : 2^(r+r) ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h')
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le le),Nat.testBit_lt_two_pow (y.isLt.trans_le le)]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_add,← mul_pow]
  rfl

theorem cover {w : Word (r + 1)} (z : w 0 = 0) : ∃ x : Row r, row x = w := by
  obtain ⟨x,eq⟩ := (bijective r).surjective (w ∘ Fin.succ)
  refine ⟨x,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact z.symm
  | succ i => rw [after,eq]; rfl

def digit {d : ℕ} (i : Fin d) : Fin (2 ^ d) :=
  ⟨2^i.val,Nat.pow_lt_pow_right (by decide) i.isLt⟩

def addBits {d : ℕ} (x y : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨x.val ^^^ y.val,Nat.xor_lt_two_pow x.isLt y.isLt⟩

variable {d : ℕ}

def code : List (Fin d) → Fin (2^d)
  | [] => 0
  | i :: l => addBits (digit i) (code l)

def permute : List (Fin d) → ℕ → ℕ
  | [], s => s
  | i :: l, s => flip d i.val (permute l s)

theorem permute_at (l : List (Fin d)) (s : ℕ) (x : Fin (2 ^ d)) :
    (permute l s).testBit x.val = s.testBit (addBits x (code l)).val := by
  induction l generalizing x with
  | nil => simp [permute,code,addBits]
  | cons i l ih =>
    rw [permute,flip_at _ _ _ _ x.isLt]
    refine Eq.trans (ih (addBits x (digit i))) ?_
    simp only [code,addBits,Nat.xor_assoc]

theorem read_code (l : List (Fin d)) (nd : l.Nodup) (i : Fin d) :
    (code l).val.testBit i.val = true ↔ i ∈ l := by
  induction l with
  | nil => simp [code]
  | cons j l ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    simp only [code,addBits,digit,Nat.testBit_xor,Nat.testBit_two_pow,List.mem_cons]
    by_cases same : i = j
    · subst j
      have off := (ih ok).not.mpr no
      simp [Bool.not_eq_true _ |>.mp off,no]
    simp [show j.val ≠ i.val from fun e => same (Fin.ext e.symm),same,ih ok]

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
