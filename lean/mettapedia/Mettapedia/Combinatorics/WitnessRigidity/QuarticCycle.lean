import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Tactic.Tauto

/-!
# An eight-cycle in a four by four determinant

Suppose the minimum cells in successive rows occupy column pairs
01, 12, 23, 30, and are normalized to exponent zero. Write the
other two entries in row i in cyclic order starting at i+2. The
first exponents are a,b,c,d, the second are w,x,y,z.

After removing the two constant terms, the determinant has eleven
terms of each sign. We show that equality of their *supports*
already forces an equality of ratios in adjacent rows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
variable {Γ : Type*} [AddCommGroup Γ]

def even (a b c d w x y z : Γ) :=
  [a,b,c,d,w+y,x+z,a+x+y,b+y+z,c+w+z,d+w+x,a+b+c+d]

def odd (a b c d w x y z : Γ) :=
  [w,x,y,z,a+c,b+d,a+b+y,a+d+x,b+c+z,c+d+w,w+x+y+z]

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def Positive (a b c d w x y z : Γ) :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z

/-- These inequalities exclude pairs of equal differences in
adjacent rows, as well as equality within an off-cycle pair. -/
def Separate (a b c d w x y z : Γ) :=
  w ≠ a ∧ w ≠ b ∧ w ≠ a+b ∧ x ≠ b ∧ x ≠ c ∧ x ≠ b+c ∧
  y ≠ c ∧ y ≠ d ∧ y ≠ c+d ∧ z ≠ d ∧ z ≠ a ∧ z ≠ a+d ∧
  w+z ≠ a ∧ w+x ≠ b ∧ x+y ≠ c ∧ y+z ≠ d

structure Bad (a b c d w x y z : Γ) : Prop where
  pos : Positive a b c d w x y z
  sep : Separate a b c d w x y z
  agree : ∀ t, t ∈ even a b c d w x y z ↔ t ∈ odd a b c d w x y z

variable {a b c d w x y z : Γ}

namespace Bad

omit [IsOrderedAddMonoid Γ] in
theorem rotate (h : Bad a b c d w x y z) : Bad b c d a x y z w := by
  obtain ⟨p,s,eq⟩ := h
  constructor
  · unfold Positive at *
    tauto
  · unfold Separate at *
    grind (splits := 24) only
  intro t
  specialize eq t
  simp only [even, odd, List.mem_cons, List.not_mem_nil, or_false] at eq ⊢
  grind (splits := 24) only

omit [IsOrderedAddMonoid Γ] in
theorem reflect (h : Bad a b c d w x y z) : Bad a d c b z y x w := by
  obtain ⟨p,s,eq⟩ := h
  constructor
  · unfold Positive at *
    tauto
  · unfold Separate at *
    grind (splits := 24) only
  intro t
  specialize eq t
  simp only [even, odd, List.mem_cons, List.not_mem_nil, or_false] at eq ⊢
  grind (splits := 24) only

theorem total (h : Bad a b c d w x y z) : a+b+c+d = w+x+y+z := by
  obtain ⟨p,s,eq⟩ := h
  have l := (eq (a+b+c+d)).mp (by simp [even])
  have r := (eq (w+x+y+z)).mpr (by simp [odd])
  unfold Positive at p
  unfold Separate at s
  simp only [even, odd, List.mem_cons, List.not_mem_nil, or_false] at l r
  grind (splits := 24) only

theorem corners (h : Bad a b c d w x y z) : c < x+y ∧ w < a+b := by
  have e := h.total
  obtain ⟨p,s,eq⟩ := h
  unfold Positive at p
  unfold Separate at s
  constructor
  · have l := (eq (c+w+z)).mp (by simp [even])
    simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at l
    grind (splits := 24) only
  · have r := (eq (c+d+w)).mpr (by simp [odd])
    simp only [even, List.mem_cons, List.not_mem_nil, or_false] at r
    grind (splits := 24) only

/-- With a = x minimal, b+y+z must match a+d+x. The resulting
equation leaves no possible match for d+w+x. -/
theorem first_pair (h : Bad a b c d w x y z) (tie : a = x)
    (b0 : a ≤ b) (y0 : a ≤ y) (z0 : a ≤ z) (w0 : a ≤ w) : False := by
  have e := h.total
  obtain ⟨l,r⟩ := h.corners
  obtain ⟨p,s,eq⟩ := h
  unfold Positive at p
  unfold Separate at s
  have forced : b+y+z = a+d+x := by
    have q := (eq (b+y+z)).mp (by simp [even])
    simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at q
    grind (splits := 24) only
  have q := (eq (d+w+x)).mp (by simp [even])
  simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at q
  grind (splits := 24) only

/-- Start at a least off-cycle entry on the even side. -/
theorem first (h : Bad a b c d w x y z) (ab : a ≤ b) (ac : a ≤ c) (ad : a ≤ d) :
    False := by
  have p := h.pos
  have s := h.sep
  unfold Positive at p
  unfold Separate at s
  have low : a ≤ w ∧ a ≤ x ∧ a ≤ y ∧ a ≤ z := by
    let m := min (min w x) (min y z)
    have hm : (m = w ∨ m = x ∨ m = y ∨ m = z) ∧ m ≤ w ∧ m ≤ x ∧ m ≤ y ∧ m ≤ z := by
      unfold m
      grind
    have eq := (h.agree m).mpr (by simp only [odd, List.mem_cons]; tauto)
    simp only [even, List.mem_cons, List.not_mem_nil, or_false] at eq
    grind (splits := 24) only
  have t : a = x ∨ a = y := by
    have eq := (h.agree a).mp (by simp [even])
    simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at eq
    grind (splits := 24) only
  rcases t with ht | ht
  · exact h.first_pair ht ab low.2.2.1 low.2.2.2 low.1
  · exact h.reflect.first_pair ht ad low.2.1 low.1 low.2.2.2

theorem impossible (h : Bad a b c d w x y z) : False := by
  have cases : (a ≤ b ∧ a ≤ c ∧ a ≤ d) ∨ (b ≤ c ∧ b ≤ d ∧ b ≤ a) ∨
      (c ≤ d ∧ c ≤ a ∧ c ≤ b) ∨ (d ≤ a ∧ d ≤ b ∧ d ≤ c) := by
    grind (splits := 24) only
  rcases cases with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,j,k⟩
  · exact h.first i j k
  · exact h.rotate.first i j k
  · exact h.rotate.rotate.first i j k
  · exact h.rotate.rotate.rotate.first i j k

end Bad
end Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
