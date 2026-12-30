import MettapediaFourColor.LocalPortSlopeSub
import MettapediaFourColor.LocalPortMomentGrowth
/-!
# Measuring the imbalance of two adjacent sites
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

namespace Half

def diff (r : Word 6) := Six.entry r 9 - Six.entry r 17

open Triangle (four four_eq)

/-- Isolate j and fill x, y, h. A nonzero difference requires k = u and k ≠ s. -/
def tally (w : Rim) : ℤ :=
  if w 1 = w 4 ∧ w 1 ≠ w 3 then
    four fun x => if x ≠ w 5 ∧ x ≠ w 6 ∧ x ≠ w 7 then
      four fun y => if y ≠ w 4 ∧ y ≠ w 5 ∧ x ≠ y then
        four fun h => if exceptJ w x y h then diff (far w y h) else 0
      else 0
    else 0
  else 0

def flag (w u : Rim) : ℤ := if w = u then 1 else 0

def score (w : Rim) :=
  flag w ![A, 0, A, B, 0, A, C, B] +
  flag w ![A, 0, A, B, 0, C, 0, B] +
  flag w ![A, 0, A, B, 0, C, B, 0] +
  flag w ![B, 0, A, B, 0, A, B, A] +
  flag w ![B, 0, A, B, 0, A, C, A] +
  flag w ![B, 0, A, B, 0, C, B, 0] -
  (flag w ![A, 0, A, B, 0, B, A, B] +
   flag w ![A, 0, A, B, 0, B, C, B] +
   flag w ![A, 0, A, B, 0, C, A, 0] +
   flag w ![B, 0, A, B, 0, B, C, A] +
   flag w ![B, 0, A, B, 0, C, 0, A] +
   flag w ![B, 0, A, B, 0, C, A, 0])

private theorem flat_diff : ∀ a b c d e f : Ink, ¬(c = f ∧ c ≠ e) →
    diff ![a, b, c, d, e, f] = 0 := by
  decide +kernel

theorem tally_eq (w : Rim) : tally w =
    ∑ x : Ink, ∑ y : Ink, ∑ h : Ink, if exceptJ w x y h then diff (far w y h) else 0 := by
  simp only [tally, four_eq]
  split_ifs with k
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · rfl
      exact (Finset.sum_eq_zero fun _ _ => ite_eq_right (fun k =>
        hy ⟨k.1.2.2.2.2.1, k.1.2.2.2.2.2, k.1.1⟩)).symm
    symm
    apply Finset.sum_eq_zero
    intro b _
    exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun k =>
      h ⟨k.1.2.1, k.1.2.2.1, k.1.2.2.2.1⟩)
  symm
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun h _ => by
      simp only [far, flat_diff _ _ _ _ _ _ k, ite_self]

abbrev key (w : Rim) := (w 1, w 2, w 3)

theorem silent {w : Rim} (other : key w ≠ (0, A, B) ∨ w 4 ≠ 0) : score w = 0 := by
  have h (u : Rim) (e : key u = (0, A, B)) (d : u 4 = 0) : flag w u = 0 :=
    ite_eq_right (fun (k : w = u) => other.elim
      (fun q => q ((congrArg key k).trans e)) (fun q => q ((congrFun k _).trans d)))
  unfold score
  repeat' rw [h _ rfl rfl]
  rfl

private theorem fixed : ∀ i j k l : Ink, let w := ![i, 0, A, B, 0, j, k, l]
    RimWord.Proper w → ¬ fill w → tally w = score w := by
  decide +kernel

theorem score_eq (w : Rim) (p : RimWord.Proper w) (h : ¬ fill w)
    (l : w 1 = 0) (m : w 2 = A) (s : w 3 = B) : tally w = score w := by
  by_cases same : w 4 = 0
  · have E : w = ![w 0, 0, A, B, 0, w 5, w 6, w 7] := by
      funext j
      fin_cases j
      exacts [rfl, l, m, s, same, rfl, rfl, rfl]
    rw [E] at p h ⊢
    exact fixed _ _ _ _ p h
  rw [silent (.inr same), tally, ite_eq_right (fun g => same (g.1.symm.trans l))]

end Half
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
