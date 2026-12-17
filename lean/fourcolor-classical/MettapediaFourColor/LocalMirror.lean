import MettapediaFourColor.LocalJointChords

/-!
# Propagation across two caps on an odd ring

Number the ring positions on its integer cover. Each edge of a spine
faces a position on one side and its reflection on the other. A colour
outside a fixed pair forces another near the reflected position. No
colouring algorithm or choice of a first matching is assumed.
-/
namespace FourColor.Augment.Local.Mirror

abbrev Colour := Fin 4
abbrev Word := ℤ → Colour
def span (m : ℤ) := 2*m+3

structure Rim (m : ℤ) (p : Word) : Prop where
  size : 2 ≤ m
  wrap : ∀ ⦃x y⦄, x ≡ y [ZMOD span m] → p x = p y
  apart : ∀ i, p i ≠ p (i+1)

/-- The spine has m vertices. The short end faces three rim edges,
the long end four. Every intermediate site sees two opposite edges. -/
structure Cap (m a : ℤ) (p q : Word) : Prop where
  next : ∀ j, 0 ≤ j → j+1 < m → q j ≠ q (j+1)
  front : ∀ j, 0 ≤ j → j < m → q j ≠ p (a+j+2) ∧ q j ≠ p (a+j+3)
  back : ∀ j, 0 ≤ j → j < m → q j ≠ p (a-j) ∧ q j ≠ p (a-j+1)
  tip : q (m-1) ≠ p (a+m+3)

def half (b : Colour → Prop) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (b x ↔ b y) → ¬(b y ↔ b z)

def pair (i j : Colour) (x : Colour) := x = i ∨ x = j

theorem pair_half (i j : Colour) (d : i ≠ j) : half (pair i j) :=
  (show ∀ i j, i ≠ j → half (pair i j) by
    unfold half pair
    decide +kernel) i j d

variable {b : Colour → Prop} {p q : Word} {m a x : ℤ}

theorem loses (h : half b) (u v w : Colour) (d : v ≠ w)
    (e : u ≠ v) (f : u ≠ w) (i : ¬b v) (j : ¬b w) : b u :=
  Classical.byContradiction fun t => h u v w e f d (iff_of_false t i) (iff_of_false i j)

/-- Two adjacent spine sites see the marked position. If the
opposite three positions all lie in the other pair, both spine sites
are forced to use the single remaining colour. -/
theorem corner (r : Rim m p) (h : half b) (t : b (p x))
    {u v : Colour} (d : u ≠ v) (e : u ≠ p x) (f : v ≠ p x)
    (y : ℤ) (l : u ≠ p (y - 1)) (l' : u ≠ p y) (n : v ≠ p y) (n' : v ≠ p (y + 1)) :
    ∃ z, b (p z) ∧ y-1 ≤ z ∧ z ≤ y+1 := by
  by_contra! a
  have b₁ := mt (a (y-1)) (by omega)
  have b₂ := mt (a y) (by omega)
  have b₃ := mt (a (y+1)) (by omega)
  have i := loses h u _ _ (by simpa using r.apart (y-1)) l l' b₁ b₂
  have j := loses h v _ _ (r.apart y) n n' b₂ b₃
  exact h u v _ d e f (iff_of_true i j) (iff_of_true j t)

def Reflects (a : ℤ) (X : ℤ → Prop) :=
  ∀ x, X x → ∃ z, X z ∧ 2*a+3-x-2 ≤ z ∧ z ≤ 2*a+3-x+2

theorem Cap.reflects (c : Cap m a p q) (r : Rim m p) (h : half b) :
    Reflects a (fun x => b (p x)) := by
  intro i t
  have hm := r.size
  have k : 0 < span m := by unfold span; omega
  let d := (i-a) % span m
  have lo : 0 ≤ d := Int.emod_nonneg _ k.ne'
  have hi : d < 2*m+3 := Int.emod_lt_of_pos _ k
  let x := if d ≤ m+3 then d else d-span m
  have eq : a+x ≡ i [ZMOD span m] := by
    have e : x ≡ i-a [ZMOD span m] := by
      unfold x
      split
      · exact Int.emod_emod _ _
      rw [Int.ModEq, Int.sub_emod]
      simp [d]
    convert e.add_left a using 1
    omega
  have hx : -m+1 ≤ x ∧ x ≤ m+3 := by
    unfold x span; split <;> omega
  have u : b (p (a+x)) := by rw [r.wrap eq]; exact t
  suffices g : ∃ z, b (p z) ∧ a+3-x-2 ≤ z ∧ z ≤ a+3-x+2 by
    obtain ⟨z,l,v,w⟩ := g
    refine ⟨z+(a+x)-i,?_,by omega,by omega⟩
    change b (p (z+(a+x)-i))
    rw [r.wrap (show z+(a+x)-i ≡ z [ZMOD span m] by
      convert (eq.add_left z).sub_right i using 1
      omega)]
    exact l
  by_cases j : 3 ≤ x ∧ x ≤ m+1
  · have l := c.front (x-2) (by omega) (by omega)
    have l' := c.front (x-3) (by omega) (by omega)
    have n := c.back (x-2) (by omega) (by omega)
    have n' := c.back (x-3) (by omega) (by omega)
    have ne : q (x-2) ≠ q (x-3) := by
      rw [show x-2=x-3+1 by omega]; exact (c.next _ (by omega) (by omega)).symm
    obtain ⟨z,l,v,w⟩ := corner r h u ne
      (by convert l.1 using 2; omega) (by convert l'.2 using 2; omega)
      (a+3-x) (by convert n.1 using 2; omega) (by convert n.2 using 2; omega)
      (by convert n'.1 using 2; omega) (by convert n'.2 using 2; omega)
    exact ⟨z,l,by omega,by omega⟩
  by_cases j' : 2-m ≤ x ∧ x ≤ 0
  · have l := c.front (1-x) (by omega) (by omega)
    have l' := c.front (-x) (by omega) (by omega)
    have n := c.back (1-x) (by omega) (by omega)
    have n' := c.back (-x) (by omega) (by omega)
    obtain ⟨z,l,v,w⟩ := corner r h u (c.next (-x) (by omega) (by omega))
      (by convert n'.1 using 2; omega) (by convert n.2 using 2 <;> omega)
      (a+3-x) (by convert l'.1 using 2; omega) (by convert l'.2 using 2; omega)
      (by convert l.1 using 2 <;> omega) (by convert l.2 using 2 <;> omega)
    exact ⟨z,l,by omega,by omega⟩
  by_cases v : 1 ≤ x ∧ x ≤ 2
  · exact ⟨a+x,u,by omega,by omega⟩
  by_cases w : x < 0
  · refine ⟨a+x+span m,?_,by unfold span; omega,by unfold span; omega⟩
    rw [r.wrap (show a+x+span m ≡ a+x [ZMOD span m] by simp [Int.ModEq])]
    exact u
  refine ⟨a+x-span m,?_,by unfold span; omega,by unfold span; omega⟩
  rw [r.wrap (show a+x-span m ≡ a+x [ZMOD span m] by simp [Int.ModEq])]
  exact u

end FourColor.Augment.Local.Mirror
