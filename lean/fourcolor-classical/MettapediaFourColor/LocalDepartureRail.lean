import MettapediaFourColor.LocalSharedDeparture
import Mathlib.Tactic.DeriveFintype

/-!
# Branches with a rank constraint

Two rails have n links and n+1 ports each. Each pair of opposite
ports is connected by a rung of length five. A request reverses the
signs at the two central vertices of its rung. Satisfying it without
changing the matching closes that rung at both ends.

Leaving any one rung open lets a perfect matching use it. Closing all
rungs leaves at least one unmatched port on each rail.
-/

namespace FourColor.Augment.Local.Departure.Rail
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

inductive Node (n : ℕ)
  | port (b : Bool) (i : Fin (n + 1))
  | link (b : Bool) (i : Fin n)
  | pin (b : Bool) (i : Fin (n + 1))
  | mid (b : Bool) (i : Fin (n + 1))
  deriving DecidableEq, Fintype
open Node
variable {n : ℕ}

inductive Arm : Node n → Node n → Prop
  | left (b : Bool) (i : Fin n) : Arm (link b i) (port b i.castSucc)
  | right (b : Bool) (i : Fin n) : Arm (link b i) (port b i.succ)
  | endEdge (b : Bool) (i : Fin (n + 1)) : Arm (port b i) (pin b i)
  | inner (b : Bool) (i : Fin (n + 1)) : Arm (pin b i) (mid b i)
  | cross (b : Bool) (i : Fin (n + 1)) : Arm (mid b i) (mid (!b) i)

theorem Arm.ne {x y : Node n} (a : Arm x y) : x ≠ y := by
  cases a <;> simp

def graph (n : ℕ) : SimpleGraph (Node n) where
  Adj x y := Arm x y ∨ Arm y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.ne rfl) (fun a => a.ne rfl)⟩

def paint (b : Bool) : F2 := if b then 1 else 0
theorem different (b : Bool) : paint b ≠ paint (!b) := by cases b <;> decide

def start : Node n → F2
  | port b _ | mid b _ => paint b
  | link b _ | pin b _ => paint (!b)

def request (j : Fin (n + 1)) : Node n → F2
  | mid b i => if i = j then paint (!b) else paint b
  | v => start v

theorem proper {x y : Node n} (a : (graph n).Adj x y) : start x ≠ start y := by
  have one {u v : Node n} (e : Arm u v) : start u ≠ start v := by
    cases e <;> first | exact different _ | exact (different _).symm
  exact a.elim one fun e => (one e).symm

/-- All links point away from the distinguished column. Only the two
ports at that column can be fixed points, when its rung is closed. -/
def mate (j : Fin (n + 1)) (useRung : Bool) : Node n → Node n
  | link b k => if k.val < j.val then port b k.castSucc else port b k.succ
  | port b i =>
    if h : i.val < j.val then link b ⟨i.val,by omega⟩
    else if h : j.val < i.val then link b ⟨i.val - 1,by omega⟩
    else if useRung then pin b i else port b i
  | pin b i => if i = j ∧ useRung then port b i else mid b i
  | mid b i => if i = j ∧ useRung then mid (!b) i else pin b i

theorem reverse (j : Fin (n + 1)) (u : Bool) : Function.Involutive (mate j u) := by
  intro x
  cases x with
  | link b k =>
    rw [mate]
    split
    · simp [mate,show k.val < j.val by omega]
    · have a : ¬k.val + 1 < j.val := by omega
      have c : j.val < k.val + 1 := by omega
      simp [mate,a,c]
  | port b i =>
    rw [mate]
    split
    · rw [mate]
      split
      · rfl
      dsimp only at *; omega
    split
    · rw [mate]
      split
      · dsimp only at *; omega
      congr 1
      apply Fin.ext
      rw [Fin.val_succ]
      dsimp
      omega
    have e : i = j := by omega
    subst i
    cases u <;> simp [mate]
  | pin b i =>
    by_cases h : i = j
    · subst i; cases u <;> simp [mate]
    simp [mate,h]
  | mid b i =>
    cases u <;> by_cases h : i = j <;> simp [mate,h]

def pick (j : Fin (n + 1)) (u : Bool) : SimpleGraph (Node n) where
  Adj x y := mate j u x = y ∧ x ≠ y
  symm := ⟨fun x _ h => ⟨h.1 ▸ reverse j u x,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem valid (j : Fin (n + 1)) (u : Bool) : State (graph n) (pick j u) start := by
  refine ⟨?_,fun _ _ _ a b => a.1.symm.trans b.1,fun _ _ e _ => proper e⟩
  rintro x y ⟨rfl,d⟩
  cases x with
  | link b k =>
    simp only [mate]
    split
    · exact .inl (.left ..)
    exact .inl (.right ..)
  | port b i =>
    rw [mate]
    split
    · exact .inr (.left b ⟨i.val,by omega⟩)
    split
    · have eq : (⟨i.val - 1,by omega⟩ : Fin n).succ = i := by
        apply Fin.ext
        rw [Fin.val_succ]
        dsimp
        omega
      right
      simpa only [eq] using Arm.right (n := n) b ⟨i.val - 1,by omega⟩
    split
    · exact .inl (.endEdge ..)
    exfalso
    apply d
    simp only [mate, *]; rfl
  | pin b i =>
    simp only [mate]
    split
    · exact .inr (.endEdge ..)
    exact .inl (.inner ..)
  | mid b i =>
    simp only [mate]
    split
    · exact .inl (.cross ..)
    exact .inr (.inner ..)

end
end FourColor.Augment.Local.Departure.Rail
