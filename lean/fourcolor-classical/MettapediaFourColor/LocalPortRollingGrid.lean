import MettapediaFourColor.LocalPortRollingDigits

/-!
# A path of additions at any bit width
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Balance

/-- The state at each junction is one shared number. All link costs
and carries are conjoined in their respective zero tests. -/
inductive Grid (w : ℕ) : ℕ → ℕ → Bool → Bool → Bool → Prop
  | single {x y z c e} (column : Column w x y z c e) :
      Grid w x y (decide (z = 0)) c e
  | join {x m y d c e t u v} (left : Grid w x m d c e) (right : Grid w m y t u v) :
      Grid w x y (d && t) (c && u) (e && v)

variable {w x y : ℕ} {d c e : Bool}

theorem clear (z : ℕ) :
    decide (z = 0) = (!bit z && decide (z / 2 = 0)) := by
  by_cases h : z / 2 = 0
  · have l : z = 0 ∨ z = 1 := by omega
    rcases l with rfl | rfl <;> rfl
  · have nz : z ≠ 0 := by omega
    simp [nz,h]

theorem regroup (a b c d : Bool) :
    ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  rw [Bool.and_assoc a b, Bool.and_assoc a c, Bool.and_left_comm b c]

theorem Grid.split (g : Grid (w + 1) x y d c e) :
    ∃ f p q, d = (p && q) ∧ Segment (bit x) (bit y) p c f ∧
      Grid w (x / 2) (y / 2) q f e := by
  induction g with
  | @single x y z c e col =>
    obtain ⟨f,s,h⟩ := col
    exact ⟨f,_,_,clear z,cell s,.single h⟩
  | join _ _ left right =>
    obtain ⟨f,p,q,rfl,l,h⟩ := left
    obtain ⟨k,s,t,rfl,r,j⟩ := right
    exact ⟨_,_,_,regroup p q s t,merge l r,.join h j⟩

theorem Grid.zero (g : Grid 0 x y d c e) : Closed d c e := by
  induction g with
  | single col =>
    obtain ⟨_,_,rfl,rfl⟩ := col
    intro top
    exact ⟨rfl,top⟩
  | join _ _ left right =>
    intro top
    obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp top
    obtain ⟨a,b⟩ := left u
    obtain ⟨m,n⟩ := right v
    simp [a,b,m,n]

/-- At every width the ring rule closes the least significant digit.
The next digit supplies its outgoing carry condition. -/
theorem Grid.cycle (g : Grid w x x d c e) : Closed d c e := by
  induction w generalizing x d c with
  | zero => exact g.zero
  | succ w ih =>
    obtain ⟨_,_,_,rfl,s,t⟩ := g.split
    exact stack (close s) (ih t)

theorem row (xy : x ≤ y) (cap : y < 2 ^ w) :
    Grid w x y (decide (x = y)) true true := by
  have col : Column w x y (y - x) true true := by
    rw [column_iff, show carry true = 0 from rfl, Nat.mul_zero]
    omega
  have same : decide (x = y) = decide (y - x = 0) := by
    by_cases h : x = y
    · simp [h]
    · have lt : y - x ≠ 0 := by omega
      simp [lt,h]
  rw [same]
  exact .single col

end Balance

end
end FourColor.Augment.Local.Port.Dual.Rolling
