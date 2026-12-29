import MettapediaFourColor.LocalPortWidenColour

/-!
# One triangular face with two of its edges stretched
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A face has two corners on one side of the cut and one on the other. -/
structure Face (H : SimpleGraph W) (side : W → Bool) where
  l : W
  r : W
  t : W
  lr : H.Adj l r
  rt : H.Adj r t
  tl : H.Adj t l
  same : side l = side r
  diff : side r ≠ side t

namespace Face
variable {side : W → Bool} (T : Face H side)

/-- The three original labels, and the sum of all three. -/
def key (X : W → F2) : Fin 4 → F2 :=
  ![X T.l,X T.r,X T.t,X T.l + X T.r + X T.t]

theorem key_add (X Y : W → F2) (i : Fin 4) :
    T.key (X+Y) i = T.key X i + T.key Y i := by
  fin_cases i <;> simp [key]
  abel

theorem keys {i j : Fin 4} (ne : i ≠ j) :
    ∃ x y, H.Adj x y ∧ ∀ X, T.key X i + T.key X j = X x + X y := by
  have tags : ∀ i j : Fin 4, i ≠ j →
      (∀ a b c : F2, ![a,b,c,a+b+c] i + ![a,b,c,a+b+c] j = a+b) ∨
      (∀ a b c : F2, ![a,b,c,a+b+c] i + ![a,b,c,a+b+c] j = b+c) ∨
      (∀ a b c : F2, ![a,b,c,a+b+c] i + ![a,b,c,a+b+c] j = c+a) := by
    decide +kernel
  rcases tags i j ne with h|h|h
  · exact ⟨_,_,T.lr,fun _ => h _ _ _⟩
  · exact ⟨_,_,T.rt,fun _ => h _ _ _⟩
  · exact ⟨_,_,T.tl,fun _ => h _ _ _⟩

end Face

/-- Boundary corners, inner ring, and centre of the heptagonal panel. -/
def outside : Fin 7 → Fin 4 := ![0,1,2,1,2,0,2]
def inside : Fin 7 → Fin 4 := ![3,0,3,0,1,3,1]
def centre : Fin 4 := 2

theorem panel (i : Fin 7) :
    inside i ≠ outside i ∧ inside i ≠ outside (i+1) ∧
    inside i ≠ inside (i+1) ∧ inside i ≠ centre := by
  revert i
  decide +kernel

end
end FourColor.Augment.Local.Port.Vertex.Widen
