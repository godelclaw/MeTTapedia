import MettapediaFourColor.LocalPortMomentShort

/-!
# Three openings on a triangle of degrees five, five and six

The outer arcs of the two fives occupy slots 0,1,2 and 2,3,4.
The six sees slots 4,5,6,0. Require every inequality except the one
at a specified opening, where the endpoint colours agree. For the
closed triangle require every inequality.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Triangle
open Fin.NatCast
abbrev Rim := Word 7

inductive Gap
  | closed | pair | left | right
  deriving DecidableEq

abbrev Hat (w : Rim) (a : Ink) := a ≠ w 0 ∧ a ≠ w 1 ∧ a ≠ w 2
abbrev Cap (w : Rim) (b : Ink) := b ≠ w 2 ∧ b ≠ w 3 ∧ b ≠ w 4

abbrev Fits (w : Rim) (d : Gap) (a b c : Ink) :=
  Hat w a ∧ Cap w b ∧ (a = b ↔ d = .pair) ∧ c ≠ a ∧ c ≠ b ∧ c ≠ w 5 ∧ c ≠ w 6 ∧
  (c = w 0 ↔ d = .left) ∧ (c = w 4 ↔ d = .right)

abbrev Stalled (w : Rim) := ∀ a b c, ¬ Fits w .closed a b c

def four (f : Ink → ℤ) := f 0 + f (0,1) + f (1,0) + f (1,1)

def tally (w : Rim) (d : Gap) : ℤ :=
  four fun a => if Hat w a then
    four fun b => if Cap w b ∧ (a = b ↔ d = .pair) then
      four fun c => if Fits w d a b c then 1 else 0
    else 0
  else 0

theorem four_eq (f : Ink → ℤ) : four f = ∑ a, f a := by
  have eq : (Finset.univ : Finset Ink) = {0,(0,1),(1,0),(1,1)} := by decide +kernel
  rw [eq]
  rw [Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),Finset.sum_singleton]
  simp only [four,add_assoc]

theorem tally_eq (w : Rim) (d : Gap) : tally w d =
    ∑ a : Ink, ∑ b : Ink, ∑ c : Ink, if Fits w d a b c then (1:ℤ) else 0 := by
  simp only [tally,four_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    exact (Finset.sum_eq_zero fun c _ => ite_eq_right (fun k => hb ⟨k.2.1,k.2.2.1⟩)).symm
  symm
  apply Finset.sum_eq_zero
  intro b _
  exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun k => h k.1)

theorem names (x y : Ink) (w : Rim) (d : Gap) (a b c : Ink) :
    Fits (fix x y ∘ w) d (fix x y a) (fix x y b) (fix x y c) ↔ Fits w d a b c := by
  simp only [Fits,Hat,Cap,Function.comp_apply,ne_eq,(fix_inj _ _).eq_iff]

theorem stalled_fix {w : Rim} (x y : Ink) (h : Stalled w) : Stalled (fix x y ∘ w) := by
  intro a b c
  obtain ⟨a,rfl⟩ := fix_surj x y a
  obtain ⟨b,rfl⟩ := fix_surj x y b
  obtain ⟨c,rfl⟩ := fix_surj x y c
  exact mt (names x y w .closed a b c).mp (h a b c)

theorem tally_fix (x y : Ink) (w : Rim) (d : Gap) :
    tally (fix x y ∘ w) d = tally w d := by
  let e := Equiv.ofBijective (fix x y) ⟨fix_inj _ _,fix_surj _ _⟩
  rw [tally_eq,tally_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => ?_
  change (if Fits w d a b c then (1:ℤ) else 0) =
    if Fits (fix x y ∘ w) d (fix x y a) (fix x y b) (fix x y c) then 1 else 0
  simp only [names]

end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
