import MettapediaFourColor.LocalPortZigzagEnds

/-!
# A sufficiently deep level profile removes the last pair
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ}

namespace Profile
variable (p : Profile G k n) (g : Geometry G)

theorem separate : Apart (p.frame g) := by
  refine ⟨fun x => decide (p.h x = 0),?_,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · change decide (p.h ((p.front g n le_rfl).ahead i) = 0) = false
      rw [Front.next_h]; simp
    change decide (p.h (p.initial.behind i) = 0) = true
    rw [Front.prev_h]; rfl
  intro x y a b e
  have v := p.slope e
  have w := p.slope e.symm
  rcases a with h|h <;> rcases b with u|u <;> simp only [h,u] <;> omega

def belt : Belt (p.frame g) n where
  width := le_trans (by decide : 2 ≤ 5) p.width
  row := p.row g
  distinct := p.distinct g
  fresh := p.clear g
  all := by
    intro x
    by_cases q : p.caps x
    · exact .inl q
    right
    unfold caps at q
    have := p.bound x
    let j := (p.h x - 1)/2
    have b : j ≤ n := by unfold j; omega
    let z := p.front g j b
    refine ⟨j,b,?_⟩
    rcases (show p.h x = 2*j + 1 ∨ p.h x = 2*j + 2 by unfold j; omega) with f|f
    · obtain ⟨i,u⟩ := (z.lower x).mp f
      exact ⟨(true,i),(p.at_lower g j b i).trans u⟩
    obtain ⟨i,u⟩ := (z.cover g x).mp f
    exact ⟨(false,i),(p.at_upper g j b i).trans u⟩
  start := p.at_lower g 0 (Nat.zero_le _)
  stop := p.at_upper g n le_rfl
  pair := by
    intro j h i
    rw [p.at_lower g j h,p.at_upper g j h]
    exact (p.front g j h).join i
  turn := by
    intro j h i
    rw [p.at_lower g j h,p.at_upper g j h]
    exact ((p.front g j h).bend i).symm
  wire := by
    intro j h i
    rw [p.at_upper g j h.le,p.at_lower g (j+1) h]
    exact (p.front g j h.le).lead i

include p g in
theorem colour (long : k * (k - 1) ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G :=
  (p.belt g).colour g (p.separate g) p.width long one

include p g in
theorem gain (long : k * (k - 1) ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {q : V → F2} {D : Finset V} (a : Narrow G q D) : ∃ v, Better G q v :=
  (p.belt g).gain g (p.separate g) p.width long one a

end Profile

end Zigzag

end
end FourColor.Augment.Local.Port.Height
