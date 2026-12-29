import MettapediaFourColor.LocalPortTurnRow

/-! # Counting ends of triples between two gaps on a circle -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
/-- Each marked position can contribute once, provided two further
marks follow it without interruption in some direction. -/
structure Score (m : Fin d → Prop) (f : Fin d → ℕ) : Prop where
  bound : ∀ i, f i ≤ 1
  paid : ∀ i, 0 < f i → m i ∧
    ((m (i+1) ∧ m (i+2)) ∨ (m (i-1) ∧ m (i-2)))

variable {m : Fin d → Prop} {f : Fin d → ℕ} (a : Score m f)
include a

/-- Two gaps at distance n leave n−1 internal positions. Two
positions pay nothing, three pay at most twice. For four or more
the bound follows by counting each once. -/
theorem interval (z : Fin d) (n : ℕ) (len : 3 ≤ n)
    (left : ¬m z) (right : ¬m (z+n)) :
    ∑ i ∈ Finset.range n, f (z+i) ≤ 2 * (n-3) := by
  have off : f (z+(↑(0:ℕ) : Fin d)) = 0 := by
    simp only [Nat.cast_zero, add_zero]
    exact Nat.eq_zero_of_not_pos fun pos => left (a.paid _ pos).1
  have gap (i : ℕ) (lo : i=1 ∨ i=2) (hi : n=i+1 ∨ n=i+2) :
      f (z+(i:Fin d)) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    rcases (a.paid _ pos).2 with e|e
    · apply right
      rcases hi with rfl|rfl
      · simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using e.1
      simpa only [Nat.cast_add,Nat.cast_ofNat,← add_assoc] using e.2
    apply left
    rcases lo with rfl|rfl
    · simpa using e.1
    simpa using e.2
  rcases len.eq_or_lt with rfl|more
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_zero,off,gap 1 (by decide) (by decide),gap 2 (by decide) (by decide)]
  rcases (show 4 ≤ n by omega).eq_or_lt with rfl|many
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,off,gap 2 (by decide) (by decide)]
    have := a.bound (z + (↑(1:ℕ) : Fin d))
    have := a.bound (z + (↑(3:ℕ) : Fin d))
    omega
  have step := Finset.sum_le_sum (s := Finset.range (n-1))
    (fun i _ => a.bound (z+((1+i:ℕ) : Fin d)))
  have split := Finset.sum_range_add (fun i : ℕ => f (z+i)) 1 (n-1)
  rw [show 1+(n-1) = n by omega,Finset.sum_range_one,off] at split
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at step
  omega

theorem split (z : Fin d) (k : ℕ) (lo : 3 ≤ k) (hi : k + 3 ≤ d)
    (left : ¬m z) (right : ¬m (z+k)) : ∑ i, f i ≤ 2 * (d-6) := by
  have one := interval a z k lo left right
  have close : ¬m (z+(k:Fin d)+((d-k:ℕ):Fin d)) := by
    rw [add_assoc, ← Nat.cast_add,show k+(d-k) = d by omega]
    simpa using left
  have two := interval a (z+k) (d-k) (by omega) right close
  have cyc : (∑ i, f i) = ∑ i ∈ Finset.range d, f (z+i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f (z+j))]
    simpa using (Equiv.sum_comp (Equiv.addLeft z) f).symm
  have parts := Finset.sum_range_add (fun j : ℕ => f (z+j)) k (d-k)
  rw [show k+(d-k) = d by omega] at parts
  simp only [Nat.cast_add,← add_assoc] at parts
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
