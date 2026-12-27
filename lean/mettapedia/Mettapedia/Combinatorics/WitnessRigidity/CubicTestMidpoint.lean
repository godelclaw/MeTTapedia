import Mettapedia.Combinatorics.WitnessRigidity.CubicTestCell

/-!
# The singleton is the intrinsic midpoint of the two doubled letters

Two tests isolate the same coefficient. Comparing them in every cell
forces an affine relation independently of all choices in the third block.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem Exact.swap (e : Exact s w (a :: b :: L)) : Exact s w (b :: a :: L) :=
  e.permute (.swap _ _ _)

theorem Exact.left (e : Exact s w (a :: b :: c :: L)) : Exact s w (a :: c :: b :: L) :=
  e.permute (.cons _ (.swap _ _ _))

theorem compare_cell (e : Exact s w [a,b,c]) (five : s.card = 5)
    (l : Levels a s 2) (m : Levels b s 2) :
    (l.x - l.y) * (m.x - m.z) = (m.x - m.y) * (l.x - l.z) := by
  have p : Costs s [a,b,c] := ⟨w,e⟩
  obtain ⟨i,hi,x,y⟩ := cell p five l m
  obtain ⟨n⟩ := triple_levels p.left.swap five
  have z : c.height i ≠ n.z :=
    fun h => l.xz (x.symm.trans ((aligned p.left five l n hi).mpr h))
  obtain ⟨r,er,_⟩ := n.cover z hi rfl
  have h := isolate e.left.swap five r l m hi er.symm x
  have k := isolate e.left.swap.left five r m l hi er.symm y
  rw [x,y,← mul_assoc] at h k
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans k.symm)

theorem midpoint (e : Exact s w [a,b,c]) (five : s.card = 5)
    (m : Levels b s 2) : m.x + m.y = 2 * m.z := by
  obtain ⟨l⟩ := triple_levels (show Costs s [a,b,c] from ⟨w,e⟩) five
  have h := compare_cell e five l m
  have k : (l.x - l.y) * (m.y - m.z) = (m.y - m.x) * (l.x - l.z) :=
    compare_cell e five l m.flip
  apply mul_left_cancel₀ (sub_ne_zero.mpr l.xy)
  calc
    _ = (l.x - l.y) * (m.x - m.z) + (l.x - l.y) * (m.y - m.z) +
        (l.x - l.y) * (2 * m.z) := by ring
    _ = _ := by rw [h,k]; ring

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
