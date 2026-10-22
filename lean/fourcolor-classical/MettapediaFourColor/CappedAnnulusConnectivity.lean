import MettapediaFourColor.CappedAnnulus

/-! A descending tree connects every admitted cap-and-annulus graph. -/

namespace FourColor.CappedAnnulus
open SimpleGraph
set_option backward.isDefEq.respectTransparency false

def gate (T : CapData) : Cap T := T.gate
def capTreeParent (T : CapData) : Cap T → Cap T := T.parent
def capTreeRank (T : CapData) : Cap T → ℕ := T.rank
theorem cap_tree (T : CapData) (v : Cap T) (different : v ≠ gate T) :
    capAdj T v (capTreeParent T v) ∧ capTreeRank T (capTreeParent T v) < capTreeRank T v :=
  T.tree v different
theorem gate_attached (T : CapData) (side : Bool) : attach T side (gate T) 0 := T.gateAttached side

theorem column_predecessor : ∀ c : Column, ∀ positive : 0 < c.val,
    (cycleGraph 16).Adj c ⟨c.val - 1,by have := c.isLt; omega⟩ := by decide +kernel

def geometricRoot (left right : CapData) (n : ℕ) : Vertex left right n := .inr (0,0)

def geometricParent (left right : CapData) (n : ℕ) : Vertex left right n → Vertex left right n
  | .inl (.inl v) => if v = gate left then .inr (0,0) else .inl (.inl (capTreeParent left v))
  | .inl (.inr v) => if v = gate right then .inr (⟨n,by omega⟩,0)
      else .inl (.inr (capTreeParent right v))
  | .inr (i,c) => if 0 < c.val then .inr (i,⟨c.val - 1,by have := c.isLt; omega⟩)
    else if 0 < i.val then .inr (⟨i.val - 1,by omega⟩,c) else .inr (i,c)

def geometricRank (left right : CapData) (n : ℕ) : Vertex left right n → ℕ
  | .inl (.inl v) => 16 * (n + 1) + 1 + capTreeRank left v
  | .inl (.inr v) => 16 * (n + 1) + 1 + capTreeRank right v
  | .inr (i,c) => 16 * i.val + c.val

theorem geometric_descending (left right : CapData) (n : ℕ) (v : Vertex left right n)
    (different : v ≠ geometricRoot left right n) :
    (graph left right n).Adj v (geometricParent left right n v) ∧
      geometricRank left right n (geometricParent left right n v) <
        geometricRank left right n v := by
  rcases v with (v | v) | ⟨i,c⟩
  · by_cases at_gate : v = gate left
    · subst v
      simp only [geometricParent,ite_true,geometricRank,graph,adjacent]
      refine ⟨⟨rfl,gate_attached left false⟩,?_⟩
      simp only [geometricRank,Fin.val_zero]
      omega
    · have descending := cap_tree left v at_gate
      simp only [geometricParent,ite_false,at_gate,geometricRank,graph,adjacent]
      exact ⟨descending.1,by omega⟩
  · by_cases at_gate : v = gate right
    · subst v
      simp only [geometricParent,ite_true,geometricRank,graph,adjacent]
      refine ⟨⟨rfl,gate_attached right true⟩,?_⟩
      simp only [geometricRank,Fin.val_zero,Fin.val_mk]
      omega
    · have descending := cap_tree right v at_gate
      simp only [geometricParent,ite_false,at_gate,geometricRank,graph,adjacent]
      exact ⟨descending.1,by omega⟩
  · by_cases around : 0 < c.val
    · simp only [geometricParent,around,ite_true,geometricRank,graph,adjacent]
      refine ⟨Or.inl ⟨rfl,column_predecessor c around⟩,?_⟩
      change 16 * i.val + (c.val - 1) < 16 * i.val + c.val
      omega
    · by_cases previous : 0 < i.val
      · simp only [geometricParent,around,previous,ite_false,ite_true,geometricRank,graph,adjacent]
        refine ⟨Or.inr (Or.inr ⟨?_,Or.inl rfl⟩),?_⟩
        · change i.val - 1 + 1 = i.val
          omega
        · change 16 * (i.val - 1) + c.val < 16 * i.val + c.val
          omega
      · have first : i = 0 := by
          apply Fin.ext
          simpa only [Fin.val_zero] using (show i.val = 0 by omega)
        have second : c = 0 := by
          apply Fin.ext
          simpa only [Fin.val_zero] using (show c.val = 0 by omega)
        exact (different (by rw [first,second]; rfl)).elim

theorem connected (left right : CapData) (n : ℕ) : (graph left right n).Connected :=
  RankedGraphConnectivity.connected _ (geometricRoot left right n)
    (geometricParent left right n) (geometricRank left right n) (geometric_descending left right n)

end FourColor.CappedAnnulus
