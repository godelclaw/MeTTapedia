import MettapediaFourColor.LocalPortPrismNest

/-!
# Reading the integer identity before and after a horizontal sweep

The arc mask is taken from the actual matching. The second round
tests the vertical jump sum of the changed field. Together the two
tests determine the integer contribution inside every pair.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable {s : Fin n → Bool}

open Fin.NatCast

def reel {α : Type*} (w : Fin n → α) (t : ℕ) := w t

theorem reel_at {α : Type*} (w : Fin n → α) (i : Fin n) : reel w i.val = w i := by
  simp [reel]

theorem reel_after {α : Type*} (w : Fin n → α) (i : Fin n) : reel w (i.val+1) = w (i+1) := by
  simp [reel]

theorem swept_col {w u : Word n} (ij : i < j) (h : u = interval w axis i j)
    (t : ℕ) (tn : t ≤ n) :
    col (reel u t) = if i.val < t ∧ t ≤ j.val then 1 - col (reel w t) else col (reel w t) := by
  have move : ∀ x : Ink, col (x+axis) = 1 - col x := by decide +kernel
  have seen : between i j (t : Fin n) ↔ i.val < t ∧ t ≤ j.val := by
    unfold between
    rcases tn.eq_or_lt with rfl|lt
    · rw [Fin.natCast_self]
      simp only [Fin.lt_def,Fin.le_def,Fin.val_zero]
      omega
    rw [Fin.natCast_eq_mk lt]
    simp only [Fin.lt_def,Fin.le_def]
    omega
  rw [h,reel,interval]
  by_cases jump : i.val < t ∧ t ≤ j.val
  · rw [ite_eq_left (seen.mpr jump),ite_eq_left jump,move]
    rfl
  rw [ite_eq_right (mt seen.mp jump),ite_eq_right jump]
  rfl

variable [Finite W]

theorem Fixed.whole {l} (stable : Fixed H z p s (l + 1)) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) :
    score (reel s) (col ∘ reel (p ∘ z)) 0 n = 0 := by
  have h := stable.balance disk ok (a := test) (by decide +kernel)
  unfold score
  rw [← Finset.range_eq_Ico,← Fin.sum_univ_eq_sum_range]
  simpa only [reel_at,reel_after,Function.comp_apply,jump,layer,col] using h

theorem Fixed.bill (stable : Fixed H z p s 2) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) {m} (read : PlanarCuts.Reads H p axis z m)
    (ij : i < m i) :
    score (reel s) (col ∘ reel (p ∘ z)) (i.val+1) (m i).val =
      rise (s i) (col (p (z (i+1)))) (col (p (z (m i)))) := by
  have nz : axis ≠ 0 := by decide +kernel
  have act := (read.1.moved i).mp ij.ne.symm
  obtain ⟨q,path,h⟩ := (disk.exact_mask ok nz read).mp (read.1.arc act)
  have last := (stable.next (.step nz path .stay)).whole disk
    (Vertex.route_proper ok (path.route nz))
  rw [paint_arc] at h
  have equal : reel s i.val = reel s (m i).val := by
    rw [reel_at,reel_at,stable.respect disk ok nz read i]
  have middle := inside (i := i.val) (j := (m i).val) ij (m i).isLt equal
    (stable.whole disk ok) last
    (fun t l => by
      change col (reel (q ∘ z) t) = _
      rw [swept_col ij h t (by omega),ite_eq_right (by omega)]
      rfl)
    (fun t l u => by
      change col (reel (q ∘ z) t) = _
      rw [swept_col ij h t (by omega),ite_eq_left ⟨l,u⟩]
      rfl)
    (fun t l u => by
      change col (reel (q ∘ z) t) = _
      rw [swept_col ij h t u,ite_eq_right (by omega)]
      rfl)
  simpa only [Function.comp_apply,reel_at,reel_after] using middle

end
end FourColor.Augment.Local.Port.Dual.Prism
