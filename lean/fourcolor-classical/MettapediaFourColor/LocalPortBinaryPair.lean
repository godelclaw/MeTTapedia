import MettapediaFourColor.LocalPortTrailSecond

/-!
# Two binary tests for an exact phase
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A pair of bits separates the ends of every edge. -/
def Fits (H : SimpleGraph W) (X Y : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → X i = X j → Y i ≠ Y j

theorem Fits.symm (f : Fits H X Y) : Fits H Y X :=
  fun _ _ e v u => f e u v

theorem Fits.third (f : Fits H X Y) :
    Fits H X (X + Y) ∧ Fits H (X + Y) Y := by
  constructor
  · intro i j e a w
    simp only [Pi.add_apply, a, add_right_inj] at w
    exact f e a w
  intro i j e a w
  simp only [Pi.add_apply, w, add_left_inj] at a
  exact f e a w

theorem read (ok : Vertex.Proper H p) (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) :
    Fits H (bit a ∘ p) (bit b ∘ p) := by
  intro i j e u v
  exact (show ∀ x y a b : Ink, x ≠ y → a ≠ 0 → b ≠ 0 → a ≠ b →
    bit a x = bit a y → bit b x ≠ bit b y by decide +kernel) _ _ _ _ (ok e) na nb d u v

/-- Assign both bits in prescribed nonparallel directions. -/
theorem write (fit : Fits H X Y) (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) :
    ∃ p, Vertex.Proper H p ∧ bit a ∘ p = X ∧ bit b ∘ p = Y := by
  have pair (i) : ∃ v, bit a v = X i ∧ bit b v = Y i :=
    (show ∀ a b : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
      ∀ x y : F2, ∃ v, bit a v = x ∧ bit b v = y by decide +kernel) _ _ na nb d _ _
  choose p h g using pair
  refine ⟨p,?_,funext h,funext g⟩
  intro i j e s
  exact fit e (by rw [← h i,← h j,s]) (by rw [← g i,← g j,s])

theorem stays (ok : Vertex.Proper H q) (na : a ≠ 0) :
    Phase H p q a ↔ bit a ∘ p = bit a ∘ q := by
  refine ⟨fun h => funext (Trail.steady h),fun eq => ⟨na,ok,fun i => ?_⟩⟩
  exact (show ∀ a x y : Ink, a ≠ 0 → bit a x = bit a y → x = y ∨ x+a = y by
    decide +kernel) a _ _ na (congrFun eq i)

end
end FourColor.Augment.Local.Port.Vertex.Binary
