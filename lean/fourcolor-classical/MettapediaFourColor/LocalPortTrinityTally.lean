import MettapediaFourColor.LocalPortTrinitySwitch
import MettapediaFourColor.LocalPortMomentGrowth
import MettapediaFourColor.LocalPortSixTypes

/-!
# Two matching columns in the opening count
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

def raw (w : Rim) (x y : Ink) : Word 6 := ![x,y,w 2,w 1,w 0,w 6]
def diff (r : Word 6) := Six.entry r 17 - Six.entry r 10

open Triangle (four four_eq)

/-- Count the fillings of xyz with h isolated. The two columns
distinguish which of the flanks repeats its opposite colour. -/
def tally (w : Rim) : ℤ :=
  four fun x => if x ≠ w 5 ∧ x ≠ w 6 then
    four fun y => if y ≠ w 2 ∧ y ≠ w 3 ∧ x ≠ y then
      four fun z => if base w x y z then diff (raw w x y) else 0
    else 0
  else 0

def flag (w u : Rim) : ℤ := if w = u then 1 else 0

def score (w : Rim) :=
  flag w ![0,A,B,0,A,0,B] + flag w ![0,A,B,0,C,0,B] + flag w ![0,A,B,A,B,C,B] -
  (flag w ![0,A,B,A,0,A,B] + flag w ![0,A,B,A,C,A,B] + flag w ![0,A,B,C,B,0,B])

private theorem at_zero : ∀ i j k l : Ink, let w := ![0,A,0,i,j,k,l]
    RimWord.Proper w → ¬ fill w → tally w = 0 := by
  decide +kernel

private theorem at_three : ∀ i j k l : Ink, let w := ![0,A,B,i,j,k,l]
    RimWord.Proper w → ¬ fill w → tally w = score w := by
  decide +kernel

theorem tally_eq (w : Rim) : tally w =
    ∑ x : Ink, ∑ y : Ink, ∑ z : Ink, if base w x y z then diff (raw w x y) else 0 := by
  simp only [tally,four_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    exact (Finset.sum_eq_zero fun z _ => ite_eq_right (fun k =>
      hy ⟨k.2.2.1,k.2.2.2.1,k.2.2.2.2.2.2.2.1⟩)).symm
  symm
  apply Finset.sum_eq_zero
  intro b _
  exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun k => h ⟨k.1,k.2.1⟩)

theorem score_eq (w : Rim) (p : RimWord.Proper w) (h : ¬ fill w)
    (l : w 0 = 0) (m : w 1 = A) (s : w 2 = B) : tally w = score w := by
  have E : w = ![0,A,B,w 3,w 4,w 5,w 6] := by
    funext j
    fin_cases j
    · exact l
    · exact m
    · exact s
    all_goals rfl
  rw [E] at p h ⊢
  exact at_three _ _ _ _ p h

theorem zero_eq (w : Rim) (p : RimWord.Proper w) (h : ¬ fill w)
    (l : w 0 = 0) (m : w 1 = A) (s : w 2 = 0) : tally w = 0 := by
  have E : w = ![0,A,0,w 3,w 4,w 5,w 6] := by
    funext j
    fin_cases j
    · exact l
    · exact m
    · exact s
    all_goals rfl
  rw [E] at p h ⊢
  exact at_zero _ _ _ _ p h

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
