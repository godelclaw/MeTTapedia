import MettapediaFourColor.LocalPortPrismBalance
import MettapediaFourColor.LocalPortMeasure

/-!
# Alternating sums on an arbitrary disk

Choose a difference and a base gap. Slide the second gap around the
rim, adding the difference on the intervening arc. Count complete
fields with the resulting word, taking the signs of the turns.
Each return diagram pairs off equal counts at opposite signs.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} [NeZero n] {a : Ink} {i j : Fin n} {w : Word n}

def rise (a : Ink) (w : Word n) (j : Fin n) : ℤ :=
  Prism.layer a w (j+1) - Prism.layer a w j

omit [NeZero n] in
theorem interval_bit (a : Ink) (w : Word n) (i j k : Fin n) :
    bit a (interval w a i j k) = bit a (w k) := by
  unfold interval
  split
  · exact (show ∀ x y : Ink, bit y (x+y) = bit y x by decide +kernel) _ _
  rfl

omit [NeZero n] in
theorem compose (a : Ink) (w : Word n) (i j k : Fin n) :
    paint (interval w a i j) a (arcBit j k) = interval w a i k := by
  funext l
  have two : w l + a + a = w l :=
    (show ∀ x y : Ink, x + y + y = x by decide +kernel) _ _
  unfold paint interval arcBit between
  split_ifs <;> first | rfl | exact two | contradiction | omega

private theorem signs {v : Word n} {m : Fin n → Fin n} (d : Diagram v a m)
    (j : Fin n) : rise a v j = -rise a v (m j) := by
  by_cases off : m j = j
  · have eq := not_not.mp (mt (d.moved j).mpr (not_not.mpr off))
    simp [rise,Prism.layer,eq,off]
  have next : m (m j) ≠ m j := by rw [d.inv]; exact Ne.symm off
  exact (show ∀ x y u v : F2, x ≠ y → u ≠ v → x ≠ u →
    Prism.height y - Prism.height x = -(Prism.height v - Prism.height u)
    by decide +kernel) _ _ _ _ ((d.moved j).mp off) ((d.moved _).mp next) (d.reversed j off)

private theorem paired (b : Measure n) (nz : a ≠ 0) (w : Word n)
    (i : Fin n) (m : Fin n → Fin n) :
    ∑ j, rise a w j * (b.part a (interval w a i j) m : ℤ) = 0 := by
  by_cases seen : ∃ u, 0 < b.part a (interval w a i u) m
  · obtain ⟨u,h⟩ := seen
    have d := b.supports h
    let x j := rise a w j * (b.part a (interval w a i j) m : ℤ)
    have neg (j) : x j = -x (m j) := by
      have flip := signs d j
      simp only [rise,Prism.layer,interval_bit] at flip
      have counts : b.part a (interval w a i j) m = b.part a (interval w a i (m j)) m := by
        by_cases fixed : m j = j
        · rw [fixed]
        have move := b.equal nz (d.arc ((d.moved j).mp fixed)) (interval w a i j)
        rwa [compose] at move
      simp only [x,rise,Prism.layer,counts,flip,neg_mul]
    have eq : ∑ j, x j = ∑ j, -x j :=
      Fintype.sum_equiv (Equiv.ofBijective m d.inv.bijective) x _ neg
    rw [Finset.sum_neg_distrib] at eq
    change ∑ j, x j = 0
    omega
  push Not at seen
  exact Finset.sum_eq_zero fun j _ => by rw [Nat.eq_zero_of_le_zero (seen j)]; simp

def Alternates (N : Word n → ℤ) :=
  ∀ a, a ≠ 0 → ∀ w i, ∑ j, rise a w j * N (interval w a i j) = 0

theorem alternating (b : Measure n) : Alternates (fun v => (b.mass v : ℤ)) := by
  intro a nz w i
  simp_rw [← b.total _ a, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => paired b nz w i m

end
end FourColor.Augment.Local.Port.Dual.Minority
