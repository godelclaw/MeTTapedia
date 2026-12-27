import MettapediaFourColor.LocalPortZigzagGeometry

/-!
# Recognizing an alternating front from levels and local hexagons
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n : ℕ}

def shell (h : V → ℕ) (i : ℕ) := Finset.univ.filter fun v => h v = i

/-- The levels run from 0 to 2n+3, with the caps at the two extremes.
For each interior pair of levels the outgoing wedges fit hexagons.
Only the first odd level is numbered around the cylinder. -/
structure Profile (G : SimpleGraph V) (k n : ℕ) where
  width : 5 ≤ k
  h : V → ℕ
  bound : ∀ x, h x ≤ 2*n + 3
  slope : ∀ {x y}, G.Adj x y → h y ≤ h x + 1
  prev : ∀ x, 0 < h x → h x < 2*n + 3 → ∃ y, G.Adj x y ∧ h y + 1 = h x
  next : ∀ x, 0 < h x → h x < 2*n + 3 → ∃ y, G.Adj x y ∧ h x + 1 = h y
  wide : ∀ j, j ≤ n → k ≤ (shell h (2*j + 1)).card
  rim : Fin k → V
  seed : Function.Injective rim
  base : ∀ x, h x = 1 ↔ ∃ i, rim i = x
  corner : ∀ i, ∃ y, h y = 2 ∧ G.Adj (rim i) y ∧ G.Adj (rim (finRotate k i)) y
  hex : ∀ j, j < n → ∀ v x y, h v = 2*j + 1 → h x = 2*j + 2 → h y = 2*j + 2 →
    x ≠ y → G.Adj v x → G.Adj v y → ∃ d e z,
      h d = 2*j + 3 ∧ h e = 2*j + 3 ∧ h z = 2*j + 4 ∧
        G.Adj x d ∧ G.Adj y e ∧ G.Adj d z ∧ G.Adj e z

structure Front (p : Profile G k n) (j : ℕ) where
  l : Fin k → V
  r : Fin k → V
  live : j ≤ n
  unique : Function.Injective l
  lower : ∀ x, p.h x = 2*j + 1 ↔ ∃ i, l i = x
  upper : ∀ i, p.h (r i) = 2*j + 2
  join : ∀ i, G.Adj (l i) (r i)
  bend : ∀ i, G.Adj (l (finRotate k i)) (r i)

def Profile.initial (p : Profile G k n) : Front p 0 where
  l := p.rim
  r i := (p.corner i).choose
  live := Nat.zero_le _
  unique := p.seed
  lower := p.base
  upper i := (p.corner i).choose_spec.1
  join i := (p.corner i).choose_spec.2.1
  bend i := (p.corner i).choose_spec.2.2

theorem two_steps {i : Fin k} (b : 5 ≤ k) :
    finRotate k (finRotate k i) ≠ i := by
  cases k with
  | zero => omega
  | succ k =>
    intro e
    have := congrArg Fin.val e
    simp only [coe_finRotate,Fin.ext_iff,Fin.val_last] at this
    split_ifs at this <;> omega

end Zigzag

end
end FourColor.Augment.Local.Port.Height
