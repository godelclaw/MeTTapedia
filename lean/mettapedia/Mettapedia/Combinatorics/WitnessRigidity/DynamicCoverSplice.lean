import Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
import Mathlib.Algebra.Group.Fin.Basic

/-!
# An excluded colour for each crossing edge

The cut is allowed to split even the three bits representing one
vertex. If it does, one-hot validity excludes some colour on that
vertex. Otherwise a crossing edge excludes a colour on its right end.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover

abbrev Colour := Fin 3
abbrev Bits (V : Type*) := V × Colour → Bool

variable {V : Type*}

def splice {A : Type*} (mask a b : A → Bool) : A → Bool :=
  fun i => if mask i then a i else b i

def encode (x : V → Colour) : Bits V := fun i => decide (x i.1 = i.2)

def Proper (E : V → V → Prop) (x : V → Colour) :=
  ∀ a b, E a b → x a ≠ x b

def Valid (E : V → V → Prop) (b : Bits V) :=
  ∃ x, Proper E x ∧ b = encode x

/-- A fixed partial witness replaces the coordinates selected by the
mask. All unselected coordinates are taken from the continuation. -/
def Works (E : V → V → Prop) (mask a : Bits V) (x : V → Colour) :=
  Valid E (splice mask a (encode x))

variable {E : V → V → Prop} {mask a : Bits V} {u v : V} {i j : Colour}

theorem left_bit {x y : V → Colour} (eq : splice mask a (encode x) = encode y)
    (hi : mask (u, i) = true) : a (u, i) = true ↔ y u = i := by
  have e := congrFun eq (u, i)
  simpa [splice, encode, hi] using congrArg (· = true) e |>.to_iff

theorem right_bit {x y : V → Colour} (eq : splice mask a (encode x) = encode y)
    (hj : mask (u, j) = false) : x u = j ↔ y u = j := by
  have e := congrFun eq (u, j)
  simpa [splice, encode, hj] using congrArg (· = true) e |>.to_iff

theorem split_excludes (h : mask (u, i) = true) (g : mask (u, j) = false)
    (E : V → V → Prop) (a : Bits V) :
    ∃ c, ∀ x, Works E mask a x → x u ≠ c := by
  by_cases fixed : ∃ k, mask (u, k) = true ∧ a (u, k) = true
  · obtain ⟨k, hk, ha⟩ := fixed
    refine ⟨j, ?_⟩
    rintro x ⟨y, _, eq⟩ e
    have same := ((left_bit eq hk).mp ha).symm.trans ((right_bit eq g).mp e)
    rw [same, g] at hk
    contradiction
  · refine ⟨i, ?_⟩
    rintro x ⟨y, _, eq⟩ e
    cases t : mask (u, y u) with
    | true => exact fixed ⟨_, t, (left_bit eq t).mpr rfl⟩
    | false =>
      rw [← (right_bit eq t).mpr rfl, e, h] at t
      contradiction

theorem crossing_excludes (edge : E u v) (a : Bits V)
    (h : mask (u, 0) = true) (g : mask (v, 0) = false) :
    ∃ w c, (w = u ∨ w = v) ∧ ∀ x, Works E mask a x → x w ≠ c := by
  by_cases hu : ∃ j, mask (u, j) = false
  · obtain ⟨j, hj⟩ := hu
    obtain ⟨c, hn⟩ := split_excludes h hj E a
    exact ⟨u, c, .inl rfl, hn⟩
  by_cases hv : ∃ i, mask (v, i) = true
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨c, hn⟩ := split_excludes hi g E a
    exact ⟨v, c, .inr rfl, hn⟩
  have L (i : Colour) : mask (u, i) = true := Bool.eq_true_of_not_eq_false
    (fun bad => hu ⟨_, bad⟩)
  have R (i : Colour) : mask (v, i) = false := Bool.eq_false_of_not_eq_true
    (fun bad => hv ⟨_, bad⟩)
  by_cases existsBit : ∃ c, a (u, c) = true
  · obtain ⟨c, hc⟩ := existsBit
    refine ⟨v, c, .inr rfl, ?_⟩
    rintro x ⟨y, hy, eq⟩ e
    exact hy u v edge (((left_bit eq (L c)).mp hc).trans ((right_bit eq (R c)).mp e).symm)
  · refine ⟨u, 0, .inl rfl, ?_⟩
    rintro x ⟨y, _, eq⟩
    exact (existsBit ⟨y u, (left_bit eq (L (y u))).mpr rfl⟩).elim

theorem path_excludes {w : V} (first : E u w) (last : E w v) (a : Bits V)
    (h : mask (u, 0) = true) (g : mask (v, 0) = false) :
    ∃ z c, (z = u ∨ z = w ∨ z = v) ∧ ∀ x, Works E mask a x → x z ≠ c := by
  cases t : mask (w, 0) with
  | false =>
    obtain ⟨z, c, e, p⟩ := crossing_excludes first a h t
    exact ⟨z, c, e.imp_right Or.inl, p⟩
  | true =>
    obtain ⟨z, c, e, p⟩ := crossing_excludes last a t g
    exact ⟨z, c, .inr e, p⟩

end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
