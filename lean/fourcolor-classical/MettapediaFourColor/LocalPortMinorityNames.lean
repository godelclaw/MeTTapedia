import MettapediaFourColor.LocalPortMinority

/-!
# The disk measure forgets the names of the colours

For a transposition use the whole layer containing its two colours.
The same mask works on both words, so unoccupied parts are handled
as well. The argument uses only the equations of the measure.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} [NeZero n] {a : Ink} {i j : Fin n} {w : Word n}

private def side (a x y : Ink) : F2 := if bit a y = bit a x then 1 else 0

private theorem turns (nz : a ≠ 0) (x : Ink) (j : Fin n) :
    changes (side a x ∘ w) j ↔ Turn w a j :=
  (show ∀ a x y z : Ink, a ≠ 0 → (side a x y ≠ side a x z ↔ bit a y ≠ bit a z)
    by decide +kernel) _ _ _ _ nz

private theorem covers {m : Fin n → Fin n} {v : Word n}
    (d : Diagram v a m) (nz : a ≠ 0)
    (same : ∀ i, bit a (v i) = bit a (w i)) (x : Ink) :
    Selects m (side a x ∘ w) := by
  have move (j) : changes (side a x ∘ w) j ↔ m j ≠ j := by
    rw [turns nz, d.moved]
    simp only [Turn,same]
  intro j
  refine ⟨(move j).mp,?_⟩
  rw [move,move,d.inv]
  exact ne_comm

theorem swap (b : Measure n) (w : Word n) {x y : Ink} (ne : x ≠ y) :
    b.mass (Equiv.swap x y ∘ w) = b.mass w := by
  let a := x+y
  have nz : a ≠ 0 := (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ ne
  let msk := side a x ∘ w
  have paint_swap : Equiv.swap x y ∘ w = paint w a msk := by
    funext j
    exact (show ∀ x y z : Ink, x ≠ y → Equiv.swap x y z =
      if side (x+y) x z = 0 then z else z+(x+y) by decide +kernel) _ _ _ ne
  rw [paint_swap,← b.total _ a,← b.total _ a]
  apply Finset.sum_congr rfl
  intro m _
  by_cases live : 0 < b.part a w m
  · exact (b.equal nz (covers (b.supports live) nz (fun _ => rfl) x) w).symm
  by_cases other : 0 < b.part a (paint w a msk) m
  · have same (j) : bit a (paint w a msk j) = bit a (w j) := paint_bit _
    exact (b.equal nz (covers (b.supports other) nz same x) w).symm
  omega

def Anonymous (N : Word n → ℤ) := ∀ (f : Equiv.Perm Ink) w, N (f ∘ w) = N w

theorem anonymous_mass (b : Measure n) : Anonymous (fun w => (b.mass w : ℤ)) := by
  intro f
  induction f using Equiv.Perm.swap_induction_on with
  | one => exact fun _ => rfl
  | swap_mul f x y ne ih =>
    intro w
    change (b.mass (Equiv.swap x y ∘ (f ∘ w)) : ℤ) = _
    rw [swap _ _ ne]
    exact ih w

end
end FourColor.Augment.Local.Port.Dual.Minority
