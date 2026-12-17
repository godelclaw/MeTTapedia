import Mettapedia.Combinatorics.WitnessRigidity.LiftMenus

/-!
# Choosing roots with fixed first differences

On a ternary line a quadratic has a linear coefficient and a square
coefficient. When the slope at a root is plus or minus the second
difference, one of the two roots has slope equal to that difference.
Orthogonal directions allow these choices simultaneously.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {X Y J : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}

def slope (q : X → Y) (v x : X) := q v + polar q v v + polar q v x

def EitherSign (a b : Y) := a = b ∨ a = -b

omit [Module F X] [Module F Y] in
theorem EitherSign.flip {a b : Y} (h : EitherSign a b) : EitherSign b a := by
  rcases h with rfl|rfl <;> simp [EitherSign]

omit [Module F X] [Module F Y] in
theorem EitherSign.chain {a b c : Y} (h : EitherSign a b) (g : EitherSign b c) :
    EitherSign a c := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [EitherSign]

def Quadratic.odd (h : Quadratic q) (z : q 0 = 0) : X →ₗ[F] Y := by
  let L (x : X) := q x + polar q x x
  have add (x y : X) : L (x+y) = L x + L y := by
    unfold L
    rw [sum_value z,h.left,h,h,symmetric y x]
    calc
      _ = q x + polar q x x + (q y + polar q y y) +
          (polar q x y + polar q x y + polar q x y) := by abel
      _ = _ := by rw [triple,add_zero]
  exact ⟨⟨L,add⟩,trit_scale add⟩

omit [Module F X] [Module F Y] in
theorem slope_zero (v : X) : slope q v 0 = q v + polar q v v := by simp [slope,polar]

omit [Module F X] [Module F Y] in
theorem slope_value (z : q 0 = 0) (x v : X) :
    q (x+v) = q x - polar q v v + slope q v x := by
  rw [sum_value z,slope,symmetric x v]
  abel

omit [Module F X] [Module F Y] in
theorem slope_move (h : Quadratic q) (v x t : X) :
    slope q v (x+t) = slope q v x + polar q v t := by
  unfold slope; rw [h]; abel

theorem ensure_root (h : Quadratic q) (z : q 0 = 0) (x v : X)
    (ok : q x = 0) (s : EitherSign (slope q v x) (polar q v v)) :
    ∃ t : X, (t = 0 ∨ t = -v) ∧ q (x+t) = 0 ∧ slope q v (x+t) = polar q v v := by
  rcases s with s|s
  · exact ⟨0,.inl rfl,by rw [add_zero];exact ⟨ok,s⟩⟩
  refine ⟨-v,.inr rfl,?_,?_⟩
  · have a := slope_value z (x + -v) v
    rw [add_assoc x,neg_add_cancel,add_zero,slope_move h,h.neg,s,← neg_add,twice,neg_neg,
      sub_add_cancel] at a
    exact a.symm.trans ok
  rw [slope_move h,h.neg,s,← neg_add,twice,neg_neg]

variable {f : J → X}

theorem fix_slopes [DecidableEq J] (h : Quadratic q) (z : q 0 = 0) (x : X) (ok : q x = 0)
    (orth : ∀ i j, i ≠ j → polar q (f i) (f j) = 0)
    (sign : ∀ i, EitherSign (slope q (f i) x) (polar q (f i) (f i)))
    (W : Submodule F X) (sub : ∀ j, f j ∈ W) (A : Finset J) :
    ∃ t ∈ W, q (x+t) = 0 ∧ ∀ i, if i ∈ A then
      slope q (f i) (x+t) = polar q (f i) (f i) else slope q (f i) (x+t) = slope q (f i) x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,W.zero_mem,by simpa using ok,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨t,wt,root,all⟩ := ih
    have unchanged := all j
    rw [ite_eq_right hj] at unchanged
    obtain ⟨u,move,zero,g⟩ := ensure_root h z (x+t) (f j) root (by rw [unchanged]; exact sign j)
    have wu : u ∈ W := by rcases move with rfl|rfl; exact W.zero_mem; exact W.neg_mem (sub _)
    refine ⟨t+u,W.add_mem wt wu,by rw [← add_assoc]; exact zero,?_⟩
    intro i
    by_cases e : i = j
    · subst i
      simpa only [mem_insert_self,ite_true,← add_assoc] using g
    have v : polar q (f i) u = 0 := by
      rcases move with rfl|rfl
      · simp [polar]
      rw [h.neg,orth _ _ e,neg_zero]
    simpa only [mem_insert,e,false_or,← add_assoc,slope_move h _ (x+t),v,add_zero] using all i

end Mettapedia.Combinatorics.WitnessRigidity.Lift
