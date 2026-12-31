import MettapediaFourColor.LocalPortPrismBill

/-!
# How planarity supplies a nested decomposition

A half-open range is complete when it contains every return from
inside the range. At its first turn the actual matching supplies
two shorter complete ranges.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable {m : Fin n → Fin n} {l r : ℕ} {w : Word n}

def Whole (m : Fin n → Fin n) (l r : ℕ) :=
  ∀ t : Fin n, l ≤ t.val → t.val < r → l ≤ (m t).val ∧ (m t).val < r

theorem Whole.tail (full : Whole m i.val r) (d : PlanarCuts.Diagram w a m)
    (ij : i ≤ m i) : Whole m ((m i).val+1) r := by
  intro t lt tr
  obtain ⟨le,u⟩ := full t (by omega) tr
  by_cases same : m t = t
  · rw [same]; exact ⟨lt,tr⟩
  have ne : m t ≠ m i := d.inv.injective.ne (by omega)
  have off : m t ≠ i := fun h => (show t ≠ m i by omega)
    ((d.inv t).symm.trans (congrArg m h))
  rcases ij.eq_or_lt with fixed|small
  · omega
  have both := d.nested i t small.ne.symm same (by omega) (by omega)
  unfold between at both
  omega

theorem middle (d : PlanarCuts.Diagram w a m) (ij : i < m i) :
    Whole m (i.val+1) (m i).val := by
  intro t it tj
  by_cases same : m t = t
  · rw [same]; exact ⟨it,tj⟩
  have ne : m t ≠ m i := d.inv.injective.ne (by omega)
  have both := d.nested i t ij.ne.symm same (by omega) (by omega)
  unfold between at both
  omega

theorem sides (d : PlanarCuts.Diagram w axis m) (ij : i < m i) :
    row (w i) = row (w (m i + 1)) ∧ row (w (i+1)) = row (w (m i)) := by
  exact (show ∀ x y u v : F2, x ≠ y → u ≠ v → x ≠ u → x = v ∧ y = u by decide +kernel)
    _ _ _ _ ((d.moved i).mp ij.ne.symm) ((d.moved (m i)).mp (by rw [d.inv]; exact ij.ne))
    (d.reversed i ij.ne.symm)

end
end FourColor.Augment.Local.Port.Dual.Prism
