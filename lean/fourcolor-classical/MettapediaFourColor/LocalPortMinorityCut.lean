import MettapediaFourColor.LocalPortMinorityRows

/-!
# A moving cut

Add the same colour to every site strictly after a gap. Two cuts
give the interval between them. The layer used for signs stays put.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r n : ℕ} [NeZero n]

def tail (w : Word n) (a : Ink) (j : Fin n) : Word n :=
  fun i => if j < i then w i + a else w i

omit [NeZero n] in
theorem tail_twice (w : Word n) (a : Ink) (i j : Fin n) :
    tail (tail w a i) a j = interval w a i j := by
  funext l
  have two := (show ∀ x y : Ink, x+y+y = x by decide +kernel) (w l) a
  unfold tail interval
  split_ifs <;> first | rfl | exact two | omega

omit [NeZero n] in
theorem undo (w : Word n) (a : Ink) (j : Fin n) : tail (tail w a j) a j = w := by
  rw [tail_twice]
  funext i
  simp [interval]

theorem unchanged (w : Word n) (a : Ink) (i j : Fin n) :
    rise a (tail w a i) j = rise a w j := by
  have eq (l : Fin n) : bit a (tail w a i l) = bit a (w l) := by
    unfold tail
    split
    · exact (show ∀ x y : Ink, bit y (x+y) = bit y x by decide +kernel) _ _
    rfl
  simp only [rise,Prism.layer,eq]

theorem equation {N : Word n → ℤ} (h : Alternates N)
    (a : Ink) (nz : a ≠ 0) (w : Word n) :
    ∑ i, rise a w i * N (tail w a i) = 0 := by
  have eq := h a nz (tail w a 0) 0
  simp_rw [unchanged,← tail_twice,undo] at eq
  exact eq

def menu (a : Ink) (j : Pos r) :=
  (List.finRange (r+r)).filter fun i => decide
    (if i.val < r then j.val ≤ i.val ∧ a.1 = 1 else j.val + r ≤ i.val ∧ a.2 = 1)

def cut (a : Ink) (j : Pos r) (x : Row r) : Row r := addBits x (code (menu a j))

def pull (a : Ink) (j : Pos r) (s : ℕ) := permute (menu a j) s

theorem pull_at (a : Ink) (j : Pos r) (s : ℕ) (x : Row r) :
    (pull a j s).testBit x.val = s.testBit (cut a j x).val :=
  permute_at _ _ _

theorem cut_twice (a : Ink) (j : Pos r) (x : Row r) : cut a j (cut a j x) = x := by
  apply Fin.ext
  simp only [cut,addBits,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

private theorem coord (u v : Bool) (x : F2) (f : Prop) [Decidable f]
    (e : v = true ↔ f ∧ x = 1) :
    bin (u ^^ v) = if f then bin u + x else bin u := by
  by_cases h : f
  · simp only [h,true_and,↓reduceIte] at e ⊢
    exact (show ∀ u v x, (v = true ↔ x = (1 : F2)) → bin (u ^^ v) = bin u + x
      by decide +kernel) _ _ _ e
  simp [h] at e
  simp [h,e]

theorem cut_at (a : Ink) (j : Pos r) (x : Row r) :
    row (cut a j x) = tail (row x) a j := by
  have nd : (menu a j).Nodup := (List.nodup_finRange _).filter _
  funext t
  cases t using Fin.cases with
  | zero => simp [origin,tail]
  | succ i =>
    have before : j < i.succ ↔ j.val ≤ i.val := by
      simp [Fin.lt_def]
    simp only [tail,after,before]
    apply Prod.ext
    · rw [apply_ite Prod.fst]
      simp only [entry,fstBit,cut,addBits,Nat.testBit_xor,Prod.fst_add]
      apply coord
      have eq := read_code _ nd ⟨i.val,by omega⟩
      simpa [menu,i.isLt,List.mem_finRange] using eq
    · rw [apply_ite Prod.snd]
      simp only [entry,sndBit,cut,addBits,Nat.testBit_xor,Prod.snd_add]
      apply coord
      have eq := read_code _ nd ⟨r+i.val,by omega⟩
      simpa [menu,show ¬r+i.val < r by omega,show j.val+r ≤ r+i.val ↔ j.val ≤ i.val by omega,
        List.mem_finRange] using eq

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
