import MettapediaFourColor.HingeReturn

/-!
# A single periodic row between two independently coloured fans

Choose the near fan at zero and the far fan at four before either
piece is coloured. Name three distinct colours at each cap. The
remaining two entries of each word are immaterial. One palette cycle
takes the middle row to a legal successor, supplying every height.
-/
namespace FourColor.FiveRingReturn.Fan
open FiveCylinder FiveBandPalette

abbrev Palette := Equiv.Perm Colour

def middle : Word := ![2,0,3,0,1]

def tick : Palette where
  toFun := ![2,0,3,1]
  invFun := ![1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem pulse : joins middle (tick ∘ middle) := by
  unfold joins rim
  decide +kernel

theorem repaint {a b : Word} (h : joins a b) (p : Palette) : joins (p ∘ a) (p ∘ b) :=
  ⟨fun i => p.injective.ne (h.1 i),fun i => p.injective.ne (h.2.1 i),
   fun i => ⟨p.injective.ne (h.2.2 i).1,p.injective.ne (h.2.2 i).2⟩⟩

/-- The order matters. Fix the colours of the centre, then two consecutive ports. -/
def name (x y z : Colour) : Palette :=
  let p := Equiv.swap x 0
  let q := p.trans (Equiv.swap (p y) 2)
  q.trans (Equiv.swap (q z) 1)

theorem names : ∀ x y z : Colour, x ≠ y → x ≠ z → y ≠ z →
    name x y z x = 0 ∧ name x y z y = 2 ∧ name x y z z = 1 := by
  decide +kernel

def rooted (a : Word) (r : Column) := rim a ∧ ∀ i, r ≠ i → a r ≠ a i

theorem near {a : Word} (h : rooted a 0) :
    ∃ p : Palette, joins (p ∘ a) middle := by
  let p := name (a 0) (a 2) (a 3)
  obtain ⟨zero,two,one⟩ := names _ _ _ (h.2 2 (by decide)) (h.2 3 (by decide)) (h.1 2)
  change p (a 0) = 0 at zero
  change p (a 2) = 2 at two
  change p (a 3) = 1 at one
  have shape : p ∘ a = ![0,p (a 1),2,1,p (a 4)] := by
    funext i
    fin_cases i
    · exact zero
    · rfl
    · exact two
    · exact one
    · rfl
  have proper : rim (p ∘ a) := fun i => p.injective.ne (h.1 i)
  refine ⟨p,?_⟩
  rw [shape] at proper ⊢
  exact (by unfold joins rim; decide +kernel :
    ∀ x y : Colour, rim ![0,x,2,1,y] → joins ![0,x,2,1,y] middle) _ _ proper

theorem far {b : Word} (h : rooted b 4) :
    ∃ p : Palette, joins middle (p ∘ b) := by
  let p := name (b 4) (b 1) (b 2)
  obtain ⟨zero,two,one⟩ := names _ _ _ (h.2 1 (by decide)) (h.2 2 (by decide)) (h.1 1)
  change p (b 4) = 0 at zero
  change p (b 1) = 2 at two
  change p (b 2) = 1 at one
  have shape : p ∘ b = ![p (b 0),2,1,p (b 3),0] := by
    funext i
    fin_cases i
    · rfl
    · exact two
    · exact one
    · rfl
    · exact zero
  have proper : rim (p ∘ b) := fun i => p.injective.ne (h.1 i)
  refine ⟨p,?_⟩
  rw [shape] at proper ⊢
  exact (by unfold joins rim; decide +kernel :
    ∀ x y : Colour, rim ![x,2,1,y,0] → joins middle ![x,2,1,y,0]) _ _ proper

def phase : ℕ → Palette
  | 0 => Equiv.refl _
  | n+1 => tick.trans (phase n)

theorem through {a : Word} (h : joins a middle) (n : ℕ) :
    Run (n+1) a (phase n ∘ middle) := by
  induction n with
  | zero => exact (Run.start h.1).step h
  | succ n ih => exact ih.step (repaint pulse (phase n))

/-- The same two fan roots and one row suffice for every positive number
of interior rows. Both palettes act on entire pieces. -/
theorem bridge {a b : Word} (ha : rooted a 0) (hb : rooted b 4) (n : ℕ) :
    ∃ p q : Palette, Run (n+2) (p ∘ a) (q ∘ b) := by
  obtain ⟨p,enter⟩ := near ha
  obtain ⟨q,leave⟩ := far hb
  exact ⟨p,q.trans (phase n),(through enter n).step (repaint leave (phase n))⟩

end FourColor.FiveRingReturn.Fan
