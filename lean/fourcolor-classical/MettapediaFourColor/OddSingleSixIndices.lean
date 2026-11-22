import MettapediaFourColor.PairedFanReconstruction

/-! Exact paired-path indices in every odd rim of width at least five. -/
namespace FourColor.OddSingleSixIndices

open SimpleGraph PairedFanReconstruction
open Fin.NatCast Fin.CommRing

def slot {m : ℕ} (p : Fin (m + 2) × Bool) : Fin (2 * m + 5) :=
  ⟨2 * p.1.val + 1 + if p.2 then 1 else 0,by
    have bound := p.1.isLt
    cases p.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

theorem slot_injective (m : ℕ) :
    Function.Injective (slot (m := m)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ equal
  have value := congrArg Fin.val equal
  cases b <;> cases c
  all_goals simp only [slot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] at value
  all_goals first
    | omega
    | have index : i = j := Fin.ext (by omega)
      subst j
      rfl

theorem slot_covers (m : ℕ) (i : Fin (2 * m + 5)) (large : 1 ≤ i.val) :
    ∃ p : Petal (m + 2), slot p = i := by
  have bound := i.isLt
  let j : Fin (m + 2) := ⟨(i.val - 1) / 2,by omega⟩
  by_cases odd : (i.val - 1) % 2 = 1
  · refine ⟨(j,true),Fin.ext ?_⟩
    simp only [slot,Fin.val_mk,ite_true,j]
    omega
  · refine ⟨(j,false),Fin.ext ?_⟩
    simp only [slot,Fin.val_mk,Bool.false_eq_true,ite_false,j]
    omega

private theorem positive_successor {n : ℕ} {a b : Fin (n + 2)}
    (positive : 0 < a.val) (equal : a = b + 1) : a.val = b.val + 1 := by
  have value := congrArg Fin.val equal
  rw [Fin.val_add,Fin.val_one] at value
  by_cases bounded : b.val + 1 < n + 2
  · rwa [Nat.mod_eq_of_lt bounded] at value
  · have bound := b.isLt
    have last : b.val + 1 = n + 2 := by omega
    rw [last,Nat.mod_self] at value
    omega

private theorem positive_cycle_iff {n : ℕ} (a b : Fin (n + 2))
    (first : 0 < a.val) (second : 0 < b.val) :
    (cycleGraph (n + 2)).Adj a b ↔ a.val = b.val + 1 ∨ b.val = a.val + 1 := by
  constructor
  · intro edge
    rcases cycleGraph_adj.mp edge with forward | backward
    · exact Or.inl (positive_successor first
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp forward))
    · exact Or.inr (positive_successor second
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp backward))
  · have lift (x y : Fin (n + 2)) (same : x.val = y.val + 1) : x = y + 1 := by
      have bounded : y.val + 1 < n + 2 := same ▸ x.isLt
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt bounded]
      exact same
    rintro (forward | backward)
    · exact cycleGraph_adj.mpr (Or.inl (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift a b forward)))
    · exact cycleGraph_adj.mpr (Or.inr (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift b a backward)))

theorem slot_row (m : ℕ) (p q : Petal (m + 2)) :
    (cycleGraph (2 * m + 5)).Adj (slot p) (slot q) ↔ row p q := by
  have first : 0 < (slot p).val := by
    rcases p with ⟨i,b⟩
    cases b <;> simp only [slot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have second : 0 < (slot q).val := by
    rcases q with ⟨j,b⟩
    cases b <;> simp only [slot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [positive_cycle_iff (slot p) (slot q) first second]
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  cases b <;> cases c
  all_goals
    simp_all only [slot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true,row,Fin.ext_iff]
    first
    | omega
    | constructor
      · rintro (forward | backward) <;> omega
      · exact False.elim

end FourColor.OddSingleSixIndices
