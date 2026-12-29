import MettapediaFourColor.LocalPortFreezeTurns
import MettapediaFourColor.LocalPortFreezeCircle

/-!
# Two multi-layer caps meeting along a cycle of hexagons
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} {c : Circle I} {h : ℕ}

/-- A marked hexagon receives two adjacent pentagons. Its two new
vertices are distinguished by the side they meet in three places. -/
inductive Node (c : Circle I) (h : ℕ) where
  | ring : Bool → Fin (h + 1) → I × Bool → Node c h
  | pole : Bool → Node c h
  | centre : Bool → (i : I) → i ∈ c.marked → Node c h
  deriving DecidableEq

open Node

def parts (c : Circle I) (h : ℕ) :
    (Node c h) ≃ ((Bool × Fin (h + 1) × I × Bool) ⊕ Bool ⊕ (Bool × ↥c.marked)) where
  toFun
    | ring s j i => .inl (s,j,i)
    | pole s => .inr (.inl s)
    | centre s i m => .inr (.inr (s,⟨i,m⟩))
  invFun
    | .inl (s,j,i) => ring s j i
    | .inr (.inl s) => pole s
    | .inr (.inr (s,⟨i,m⟩)) => centre s i m
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨s,j,i⟩|s|⟨s,i,m⟩) <;> rfl

instance [Fintype I] : Fintype (Node c h) := Fintype.ofEquiv _ (parts c h).symm

theorem size [Fintype I] :
    Fintype.card (Node c h) = 2 * ((h + 1) * (Fintype.card I * 2)) + (2 + 2*c.marked.card) := by
  rw [Fintype.card_congr (parts c h)]
  simp

/-- On each side the even positions meet the other side. The two
odd positions of a sector have degree five when its centre is opened. -/
abbrev top (s : Bool) (i : I) : (Node c h) := ring s 0 (i,false)
abbrev tip (s : Bool) (i : I) : (Node c h) := ring s 0 (i,true)

variable [Fintype I] [DecidableEq I]

def cap (c : Circle I) (h : ℕ) (s : Bool) : List (Node c h) :=
  (c.cycle s).map (ring s (Fin.last h))

def outward (c : Circle I) (s : Bool) (j : Fin (h + 1)) (v : I × Bool) : List (Node c h) :=
  if m : j.val < h then
    [ring s ⟨j.val+1,by omega⟩ (c.roll s v), ring s ⟨j.val+1,by omega⟩ v]
  else [pole s]

def fromLeft (c : Circle I) (h : ℕ) (s : Bool) (i : I) : List (Node c h) :=
  if e : i ∈ c.marked then [centre s i e]
  else [top (!s) (c.turn (!s) i), tip (!s) i]

def toRight (c : Circle I) (h : ℕ) (s : Bool) (i : I) : List (Node c h) :=
  if e : i ∈ c.marked then [centre (!s) i e, centre s i e] else []

def inner (c : Circle I) (h : ℕ) (s : Bool) : I × Bool → List (Node c h)
  | (i,false) => c.fromLeft h s (c.turn (!s) i) ++
      top (!s) (c.turn (!s) i) :: c.toRight h s i
  | (i,true) => if e : i ∈ c.marked then [centre s i e] else [top (!s) (c.turn (!s) i)]

def inward (c : Circle I) (s : Bool) (j : Fin (h + 1)) (v : I × Bool) : List (Node c h) :=
  if m : 0 < j.val then
    [ring s ⟨j.val-1,by omega⟩ ((c.roll s).symm v), ring s ⟨j.val-1,by omega⟩ v]
  else c.inner h s v

def star (c : Circle I) (h : ℕ) : (Node c h) → List (Node c h)
  | pole s => c.cap h s
  | centre s i m => [tip s i, top s i, centre (!s) i m, top (!s) i, top s (c.turn s i)]
  | ring s j v => ring s j (c.roll s v) ::
      (c.outward s j v ++ ring s j ((c.roll s).symm v) :: c.inward s j v)

omit [Fintype I] [DecidableEq I] in
theorem outward_up (s : Bool) (j : Fin h) (v : I × Bool) :
    c.outward s j.castSucc v = [ring s j.succ (c.roll s v),ring s j.succ v] :=
  dite_eq_left j.isLt

omit [Fintype I] [DecidableEq I] in
theorem outward_end (s : Bool) (v : I × Bool) :
    c.outward s (Fin.last h) v = [pole s] := dite_eq_right (by simp)

omit [Fintype I] in
theorem inward_down (s : Bool) (j : Fin h) (v : I × Bool) :
    c.inward s j.succ v = [ring s j.castSucc ((c.roll s).symm v),ring s j.castSucc v] :=
  dite_eq_left (Nat.succ_pos _)

omit [Fintype I] in
theorem inward_origin (s : Bool) (v : I × Bool) :
    c.inward s (0 : Fin (h + 1)) v = c.inner h s v := dite_eq_right (by simp)

@[simp] theorem cap_mem (s : Bool) (x : (Node c h)) :
    x ∈ c.cap h s ↔ ∃ v, x = ring s (Fin.last h) v := by
  simp [cap,eq_comm]

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
