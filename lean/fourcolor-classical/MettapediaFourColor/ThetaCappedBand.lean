import MettapediaFourColor.ThetaWheelFiveSevenExample
import MettapediaFourColor.AlternatingAnnularBand

/-!
# A geometric annulus with coupled or collapsed end caps

Each end is either a fixed coupled 5/7-wheel disk or its nine-vertex
collapsed cap. The intervening triangular annulus has sixteen columns
and arbitrarily many rows. This describes the graph by incidences and
cap shapes, independently of colouring or a reduction history.

The collapsed state includes degree-three ports. It is deliberately
part of the geometric domain rather than an asserted preservation of
the degree-five/six/seven subclass.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

def capSize (full : Bool) : ℕ := if full then 28 else 9
abbrev Cap (full : Bool) := Fin (capSize full)
instance (full : Bool) : NeZero (capSize full) := ⟨by cases full <;> decide⟩
abbrev Row (n : ℕ) := Fin (n + 1)
abbrev Column := Fin 16
abbrev Vertex (left right : Bool) (n : ℕ) :=
  (Cap left ⊕ Cap right) ⊕ (Row n × Column)

def originalCap (side : Bool) (v : Cap true) : ThetaWheelFiveSevenExample.V :=
  ⟨(if side then 28 else 0) + v.val,by
    have bound : v.val < 28 := v.isLt
    cases side <;> simp <;> omega⟩

def originalRow (c : Column) : ThetaWheelFiveSevenExample.V := ⟨56 + c.val,by omega⟩

def capAdj : (full : Bool) → Cap full → Cap full → Prop
  | true,u,v => ThetaWheelFiveSevenExample.graph.Adj (originalCap false u) (originalCap false v)
  | false,u,v => (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)

instance (full : Bool) : DecidableRel (capAdj full) := by
  cases full <;> unfold capAdj <;> infer_instance

theorem cap_symm (full : Bool) (u v : Cap full) : capAdj full u v → capAdj full v u := by
  cases full
  · simpa only [capAdj] using (Or.symm :
      ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)) → ((v = 0 ∧ u ≠ 0) ∨ (u = 0 ∧ v ≠ 0)))
  · exact fun edge => edge.symm

theorem cap_loopless (full : Bool) (u : Cap full) : ¬ capAdj full u u := by
  cases full
  · simp [capAdj]
  · exact ThetaWheelFiveSevenExample.graph.irrefl

def attach : (full : Bool) → Bool → Cap full → Column → Prop
  | true,side,v,c => ThetaWheelFiveSevenExample.graph.Adj (originalCap side v) (originalRow c)
  | false,_,v,c => v = 0 ∨ c.val = 2 * (v.val - 1) ∨ c.val = 2 * (v.val - 1) + 1

instance (full side : Bool) : DecidableRel (attach full side) := by
  cases full <;> unfold attach <;> infer_instance

def endpoint {n : ℕ} (side : Bool) (i : Row n) : Prop := i.val = if side then n else 0

def rowAdj {n : ℕ} (u v : Row n × Column) : Prop :=
  (u.1 = v.1 ∧ (cycleGraph 16).Adj u.2 v.2) ∨
  (u.1.val + 1 = v.1.val ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1)) ∨
  (v.1.val + 1 = u.1.val ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1))

def adjacent (left right : Bool) (n : ℕ) : Vertex left right n → Vertex left right n → Prop
  | .inl (.inl u), .inl (.inl v) => capAdj left u v
  | .inl (.inr u), .inl (.inr v) => capAdj right u v
  | .inl (.inl u), .inr (i,c) => endpoint false i ∧ attach left false u c
  | .inl (.inr u), .inr (i,c) => endpoint true i ∧ attach right true u c
  | .inr (i,c), .inl (.inl u) => endpoint false i ∧ attach left false u c
  | .inr (i,c), .inl (.inr u) => endpoint true i ∧ attach right true u c
  | .inr u, .inr v => rowAdj u v
  | _, _ => False

instance (left right : Bool) (n : ℕ) : DecidableRel (adjacent left right n) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) <;>
    dsimp only [adjacent,endpoint,rowAdj] <;> infer_instance

theorem adjacent_symm (left right : Bool) (n : ℕ) :
    ∀ u v, adjacent left right n u v → adjacent left right n v u := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact cap_symm left u v edge
  · exact edge.elim
  · exact edge
  · exact edge.elim
  · exact cap_symm right u v edge
  · exact edge
  · exact edge
  · exact edge
  · rcases edge with ⟨same,around⟩ | next | prev
    · exact Or.inl ⟨same.symm,around.symm⟩
    · exact Or.inr (Or.inr next)
    · exact Or.inr (Or.inl prev)

theorem adjacent_loopless (left right : Bool) (n : ℕ) (v : Vertex left right n) :
    ¬ adjacent left right n v v := by
  rcases v with (v | v) | ⟨i,c⟩
  · exact cap_loopless left v
  · exact cap_loopless right v
  · simp [adjacent,rowAdj]

def graph (left right : Bool) (n : ℕ) : SimpleGraph (Vertex left right n) where
  Adj := adjacent left right n
  symm := ⟨adjacent_symm left right n⟩
  loopless := ⟨adjacent_loopless left right n⟩

instance (left right : Bool) (n : ℕ) : DecidableRel (graph left right n).Adj :=
  inferInstanceAs (DecidableRel (adjacent left right n))

instance (left right : Bool) (n : ℕ) : (graph left right n).LocallyFinite :=
  fun _v => Subtype.fintype _

@[simp] theorem adj_left (left right : Bool) (n : ℕ) (u v : Cap left) :
    (graph left right n).Adj (.inl (.inl u)) (.inl (.inl v)) ↔ capAdj left u v := Iff.rfl

@[simp] theorem adj_right (left right : Bool) (n : ℕ) (u v : Cap right) :
    (graph left right n).Adj (.inl (.inr u)) (.inl (.inr v)) ↔ capAdj right u v := Iff.rfl

@[simp] theorem adj_cross (left right : Bool) (n : ℕ) (u : Cap left) (v : Cap right) :
    ¬ (graph left right n).Adj (.inl (.inl u)) (.inl (.inr v)) := not_false

theorem vertex_count (left right : Bool) (n : ℕ) :
    Fintype.card (Vertex left right n) = capSize left + capSize right + 16 * (n + 1) := by
  simp only [Vertex,Cap,Row,Column,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem unbounded (left right : Bool) (bound : ℕ) :
    ∃ n, bound < Fintype.card (Vertex left right n) := by
  refine ⟨bound,?_⟩
  rw [vertex_count]
  omega

theorem cap_contract_count (right : Bool) (n : ℕ) :
    Fintype.card (Vertex true right n) = Fintype.card (Vertex false right n) + 19 := by
  simp only [vertex_count,capSize,Bool.false_eq_true,ite_false,ite_true]
  omega

end FourColor.ThetaCappedBand
