import MettapediaFourColor.LocalPortMinoritySweep

/-!
# Comparing integer sums by their threshold sets

A Boolean column at level k marks precisely the rows with at least
k hits. Comparing all levels therefore compares integer counts,
without assuming an overflow convention.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r n : ℕ}

def hits (r : ℕ) {α : Type} (f : α → ℕ) : List α → ℕ → ℕ
  | [], t => if t = 0 then one r else 0
  | i :: l, t => hits r f l t ||| (f i &&& hits r f l (t-1))

def cost (x : Row r) (s : ℕ) : ℕ := if s.testBit x.val then 1 else 0

theorem cost_eq (x : Row r) (s : ℕ) [Decidable (Lit x s)] :
    cost x s = if Lit x s then 1 else 0 := by
  unfold cost Lit
  split_ifs <;> rfl

theorem lit_hits {α : Type} (x : Row r) (f : α → ℕ) (l : List α) (t : ℕ) :
    Lit x (hits r f l t) ↔ t ≤ (l.map (fun i => cost x (f i))).sum := by
  induction l generalizing t with
  | nil => by_cases z : t = 0 <;> simp [hits,z]
  | cons i l ih =>
    rw [hits,lit_or,lit_and,ih,ih,List.map_cons,List.sum_cons]
    classical
    rw [cost_eq]
    by_cases ok : Lit x (f i) <;>
      simp only [ok, ↓reduceIte,true_and,false_and,or_false] <;> omega

def balance (r : ℕ) (f g : Fin n → ℕ) :=
  (List.range (n+1)).all fun t =>
    hits r f (List.finRange n) t == hits r g (List.finRange n) t

theorem at_level (x : Row r) (f : Fin n → ℕ) (t : ℕ) :
    Lit x (hits r f (List.finRange n) t) ↔ t ≤ ∑ i, cost x (f i) := by
  rw [lit_hits,← List.ofFn_eq_map,List.sum_ofFn]

theorem limit (x : Row r) (f : Fin n → ℕ) :
    ∑ i, cost x (f i) ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by unfold cost; split <;> decide
    _ = _ := by simp

theorem balanced {f g : Fin n → ℕ} (x : Row r) (h : balance r f g = true) :
    ∑ i, cost x (f i) = ∑ i, cost x (g i) := by
  have cmp (t) (bound : t ≤ n) : t ≤ ∑ i, cost x (f i) ↔ t ≤ ∑ i, cost x (g i) := by
    have read := List.all_eq_true.mp h t (List.mem_range.mpr (by omega))
    rw [← at_level,← at_level,beq_iff_eq.mp read]
  exact Nat.le_antisymm ((cmp _ (limit x f)).mp le_rfl) ((cmp _ (limit x g)).mpr le_rfl)

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
