import MettapediaFourColor.PairedFanReconstruction
import MettapediaFourColor.TwoTipPairedFan

/-!
# Exact paired-path roles around a ten-valent mixed wheel

Two tips have indices zero and twice k plus one. The remaining indices
form paired paths of k and four-minus-k pairs. Arithmetic supplies their
complete partition, injectivity and exact path adjacency, including empty
paths. There is no enumeration of graph instances or colourings.
-/
namespace FourColor.TwoTipFourIndices

open SimpleGraph PairedFanReconstruction
open Fin.NatCast Fin.CommRing

def offset {m : ℕ} (p : Petal m) : ℕ := 2 * p.1.val + if p.2 then 1 else 0

theorem offset_lt {m : ℕ} (p : Petal m) : offset p < 2 * m := by
  rcases p with ⟨i,b⟩
  have bound := i.isLt
  cases b <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem offset_injective (m : ℕ) : Function.Injective (offset (m := m)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ equal
  cases b <;> cases c
  all_goals simp only [offset,Bool.false_eq_true,ite_false,ite_true] at equal
  all_goals first
    | omega
    | have same : i = j := Fin.ext (by omega)
      subst j
      rfl

theorem offset_covers (m r : ℕ) (bound : r < 2 * m) : ∃ p : Petal m, offset p = r := by
  let i : Fin m := ⟨r / 2,by omega⟩
  by_cases odd : r % 2 = 1
  · exact ⟨(i,true),by simp only [offset,ite_true,i]; omega⟩
  · exact ⟨(i,false),by simp only [offset,Bool.false_eq_true,ite_false,i]; omega⟩

theorem offset_row {m : ℕ} (p q : Petal m) :
    row p q ↔ offset p = offset q + 1 ∨ offset q = offset p + 1 := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  cases b <;> cases c
  all_goals simp only [offset,row,Bool.false_eq_true,ite_false,ite_true,Fin.ext_iff]
  all_goals
    first
    | omega
    | constructor <;> rintro (first | second) <;> omega

variable (k : ℕ) (bound : k ≤ 4)

def tip : Fin 10 := ⟨2 * k + 1,by omega⟩

def first (p : Petal k) : Fin 10 := ⟨offset p + 1,by have := offset_lt p; omega⟩

def second (p : Petal (4 - k)) : Fin 10 :=
  ⟨2 * k + 2 + offset p,by have := offset_lt p; omega⟩

def slot : Petal k ⊕ Petal (4 - k) → Fin 10 := Sum.elim (first k bound) (second k bound)

theorem slot_positive (p : Petal k ⊕ Petal (4 - k)) : 0 < (slot k bound p).val := by
  cases p <;> simp only [slot,Sum.elim_inl,Sum.elim_inr,first,second,Fin.val_mk] <;> omega

theorem slot_ne_tip (p : Petal k ⊕ Petal (4 - k)) : slot k bound p ≠ tip k bound := by
  intro same
  have value := congrArg Fin.val same
  cases p with
  | inl p =>
    have := offset_lt p
    simp only [slot,Sum.elim_inl,first,tip,Fin.val_mk] at value
    omega
  | inr p =>
    simp only [slot,Sum.elim_inr,second,tip,Fin.val_mk] at value
    omega

theorem slot_injective : Function.Injective (slot k bound) := by
  rintro (p | p) (q | q) same
  all_goals have value := congrArg Fin.val same
  · have equal : offset p = offset q := by
      simpa only [slot,Sum.elim_inl,first,Fin.val_mk,add_left_inj] using value
    exact congrArg Sum.inl (offset_injective k equal)
  · have := offset_lt p
    simp only [slot,Sum.elim_inl,Sum.elim_inr,first,second,Fin.val_mk] at value
    omega
  · have := offset_lt q
    simp only [slot,Sum.elim_inl,Sum.elim_inr,first,second,Fin.val_mk] at value
    omega
  · have equal : offset p = offset q := by
      simpa only [slot,Sum.elim_inr,second,Fin.val_mk,add_right_inj] using value
    exact congrArg Sum.inr (offset_injective (4 - k) equal)

theorem slot_covers (i : Fin 10) (positive : i ≠ 0) (away : i ≠ tip k bound) :
    ∃ p, slot k bound p = i := by
  have low : 1 ≤ i.val := by
    by_contra small
    exact positive (Fin.ext (by simp only [Fin.val_zero]; omega))
  have notTip : i.val ≠ 2 * k + 1 := fun same => away (Fin.ext same)
  by_cases before : i.val < 2 * k + 1
  · obtain ⟨p,value⟩ := offset_covers k (i.val - 1) (by omega)
    refine ⟨.inl p,Fin.ext ?_⟩
    simp only [slot,Sum.elim_inl,first,Fin.val_mk,value]
    omega
  · obtain ⟨p,value⟩ := offset_covers (4 - k) (i.val - (2 * k + 2))
      (by have := i.isLt; omega)
    refine ⟨.inr p,Fin.ext ?_⟩
    simp only [slot,Sum.elim_inr,second,Fin.val_mk,value]
    omega

private theorem positive_successor {a b : Fin 10} (positive : 0 < a.val)
    (equal : a = b + 1) : a.val = b.val + 1 := by
  have value := congrArg Fin.val equal
  rw [Fin.val_add,Fin.val_one] at value
  by_cases bounded : b.val + 1 < 10
  · rwa [Nat.mod_eq_of_lt bounded] at value
  · have last : b.val + 1 = 10 := by have := b.isLt; omega
    rw [last,Nat.mod_self] at value
    omega

private theorem positive_cycle_iff (a b : Fin 10) (first : 0 < a.val) (second : 0 < b.val) :
    (cycleGraph 10).Adj a b ↔ a.val = b.val + 1 ∨ b.val = a.val + 1 := by
  constructor
  · intro edge
    rcases cycleGraph_adj.mp edge with forward | backward
    · exact Or.inl (positive_successor first
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp forward))
    · exact Or.inr (positive_successor second
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp backward))
  · have lift (x y : Fin 10) (same : x.val = y.val + 1) : x = y + 1 := by
      have bounded : y.val + 1 < 10 := same ▸ x.isLt
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt bounded]
      exact same
    rintro (forward | backward)
    · exact cycleGraph_adj.mpr (Or.inl (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift a b forward)))
    · exact cycleGraph_adj.mpr (Or.inr (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift b a backward)))

theorem slot_row (p q : Petal k ⊕ Petal (4 - k)) :
    (cycleGraph 10).Adj (slot k bound p) (slot k bound q) ↔
      match p,q with
      | .inl p,.inl q => row p q
      | .inr p,.inr q => row p q
      | _,_ => False := by
  rw [positive_cycle_iff _ _ (slot_positive k bound p) (slot_positive k bound q)]
  rcases p with p | p <;> rcases q with q | q
  · have relation := offset_row p q
    simp only [slot,Sum.elim_inl,first,Fin.val_mk]
    rw [relation]
    constructor <;> rintro (forward | backward) <;> omega
  · have := offset_lt p
    simp only [slot,Sum.elim_inl,Sum.elim_inr,first,second,Fin.val_mk]
    constructor
    · rintro (forward | backward) <;> omega
    · exact False.elim
  · have := offset_lt q
    simp only [slot,Sum.elim_inl,Sum.elim_inr,first,second,Fin.val_mk]
    constructor
    · rintro (forward | backward) <;> omega
    · exact False.elim
  · have relation := offset_row p q
    simp only [slot,Sum.elim_inr,second,Fin.val_mk]
    rw [relation]
    constructor <;> rintro (forward | backward) <;> omega

end FourColor.TwoTipFourIndices
