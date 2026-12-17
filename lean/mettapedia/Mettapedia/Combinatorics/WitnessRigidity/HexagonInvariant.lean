import Mettapedia.Combinatorics.WitnessRigidity.HexagonWord

/-!
# Invariance of the equations under a change of representative
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

def offset (t : F) (b : Bool) : F := if b then -t else t

theorem total_move (v : Word) (t : F) (b : Bool) :
    total (v+t • axis) b = total v b + offset t b := by
  cases b <;> simp [total,side,axis,offset] <;> ring

def change (v : Word) (h t : F) (b : Bool) :=
  offset t b * (h - total v (!b)) - t^2

private theorem scalar :
    ∀ x a b h t : F, ∀ s : F, s = 1 ∨ s = -1 →
      (x+t*s)^2-a+s*(h-(b-t))*(x+t*s) =
        x^2-a+s*(h-b)*x+(t*(h-b)-t^2) := by
  intro x a b h t s e
  have p := triple (t*x)
  have q := triple (t*t)
  rcases e with rfl|rfl
  · linear_combination p + q
  linear_combination -p + q

theorem row_move (v m : Word) (h t : F) (i : Cell) :
    row (v+t • axis) m h i = row v m h i + change v h t i.1 := by
  rcases i with ⟨b,i⟩
  have e : side i = 1 ∨ side i = -1 := by unfold side; split <;> simp
  cases b
  · simp only [row,change,Pi.add_apply,Pi.smul_apply,smul_eq_mul,total_move,axis,
      offset,Bool.not_false,Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg]
    exact scalar _ _ _ _ _ _ e
  simp only [row,change,Pi.add_apply,Pi.smul_apply,smul_eq_mul,total_move,axis,
    offset,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  convert scalar (v (true,i)) (m (true,i)) (total v false) h (-t) _ e using 1 <;> ring

theorem center_move (v : Word) (h t : F) :
    center (v+t • axis) h + change v h t false + change v h t true = center v h := by
  simp [center,total_move,change,offset]
  linear_combination -triple (t*t)

theorem invariant (v m : Word) (h t : F) : uniform (v+t • axis) m h ↔ uniform v m h := by
  unfold uniform
  simp only [row_move,add_left_inj]
  rw [← center_move v h t]
  have e : ∀ a b c d e : F, a+b+(c+d)+e = a+c+(e+b+d) := by intros; abel
  rw [e]

theorem descend (m : Word) (h : F) : uniform (expand (project m)) m h ↔ Accepts h m := by
  rw [representative,invariant]; rfl

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
