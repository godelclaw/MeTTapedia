import MettapediaFourColor.LocalPortOmit

/-!
# An eight-sided rim with only two opposite openings

If a colour misses the first five sites but cannot be used at
an opening outside positions 0 and 4, its only occurrences are
at 5 and 7. Name it C, name the first two colours 0 and A, and
use only difference B. Try the cut after 4 or after 7 followed
if necessary by the cut after 4.
-/
namespace FourColor.Augment.Local.Port.Dual.Eight
open Mettapedia.GraphTheory.FourColor RimWord
set_option synthInstance.maxSize 4096

abbrev I := Fin 8
abbrev W := Word 8
abbrev A : Ink := (0,1)
abbrev B : Ink := (1,0)
abbrev C : Ink := (1,1)

abbrev free (w : W) :=
  ∃ x : Ink, x ≠ w 0 ∧ x ≠ w 4 ∧ ∀ i j : I, w i = x → w j = x → i = j

abbrev cut (i : I) (P : W → Prop) (w : W) :=
  Turn w B i ∧ ∀ j, j ≠ i → Turn w B j → P (interval w B i j)

abbrev lastCut (w : W) := free w ∨ cut 4 free w

abbrev good (w : W) := lastCut w ∨ cut 7 lastCut w

theorem rules : ∀ x y v t : Ink, x ≠ A → x ≠ C → y ≠ x → y ≠ C → v ≠ y → v ≠ C →
    t ≠ C → good ![0,A,x,y,v,C,t,C] := by
  decide +kernel

theorem reach {w : W} (adj : Proper w) (a : w 0 = 0) (b : w 1 = A)
    (miss : ∀ i : Fin 5, w i.castSucc.castSucc.castSucc ≠ C) : good w := by
  by_cases now : free w
  · exact .inl (.inl now)
  have both : w 5 = C ∧ w 7 = C := by
    have ne (i j : I) (e : w i = C) (h : w j = C) (n : i ≠ j) :
        (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) := by
      have loc (l : I) (g : w l = C) : l = 5 ∨ l = 6 ∨ l = 7 := by
        fin_cases l
        · exact (miss 0 g).elim
        · exact (miss 1 g).elim
        · exact (miss 2 g).elim
        · exact (miss 3 g).elim
        · exact (miss 4 g).elim
        all_goals decide
      have ni : i+1 ≠ j := fun z => adj i (e.trans (h.symm.trans (congrArg w z.symm)))
      have nj : j+1 ≠ i := fun z => adj j (h.trans (e.symm.trans (congrArg w z.symm)))
      exact (show ∀ i j : I, (i = 5 ∨ i = 6 ∨ i = 7) → (j = 5 ∨ j = 6 ∨ j = 7) →
        i ≠ j → i+1 ≠ j → j+1 ≠ i → (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5)
        by decide +kernel) _ _ (loc _ e) (loc _ h) n ni nj
    by_contra fail
    apply now
    refine ⟨C,(miss 0).symm,(miss 4).symm,fun i j e h => ?_⟩
    by_contra n
    rcases ne i j e h n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fail ⟨e,h⟩
    exact fail ⟨h,e⟩
  have eq : ![0,A,w 2,w 3,w 4,C,w 6,C] = w := by
    funext l
    fin_cases l
    · exact a.symm
    · exact b.symm
    · rfl
    · rfl
    · rfl
    · exact both.1.symm
    · rfl
    exact both.2.symm
  have e := rules (w 2) (w 3) (w 4) (w 6) ((adj 1).symm.trans_eq b) (miss 2)
    (adj 2).symm (miss 3) (adj 3).symm (miss 4) ((adj 6).trans_eq both.2)
  rwa [eq] at e

end FourColor.Augment.Local.Port.Dual.Eight
