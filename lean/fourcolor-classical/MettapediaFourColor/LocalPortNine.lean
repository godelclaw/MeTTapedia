import MettapediaFourColor.LocalPortEight

/-!
# Three gaps on a nine-sided rim

The groups of positions are 0, 1234 and 5678. Only the three gaps
separating these groups are used. The return gap of each exchange
must cross in the opposite direction. Stop if a
colour occurs at most once and avoids the first site.
-/
namespace FourColor.Augment.Local.Port.Dual.Nine
open Mettapedia.GraphTheory.FourColor RimWord
set_option synthInstance.maxSize 4096

abbrev I := Fin 9
abbrev W := Word 9

abbrev free (w : W) :=
  ∃ x : Ink, x ≠ w 0 ∧ ∀ i : I, w i = x → ∀ j : I, w j = x → i = j

abbrev step (P : W → Prop) (w : W) :=
  free w ∨ ∃ a : Ink, a ≠ 0 ∧ ∃ i : I, (i = 0 ∨ i = 4 ∨ i = 8) ∧ Turn w a i ∧
    ∀ j, bit a (w i) ≠ bit a (w j) → Turn w a j → P (interval w a i j)

abbrev good := step (step (step free))

open Eight (A B C)

abbrev tail (x y v : Ink) := ∀ b : Ink, b ≠ v → ∀ c : Ink, c ≠ b →
    ∀ d : Ink, d ≠ c → ∀ e : Ink, e ≠ d → e ≠ 0 →
    good ![0,A,x,y,v,b,c,d,e]

private theorem check_a : tail 0 A 0 := by decide +kernel
private theorem check_b : tail 0 A B := by decide +kernel
private theorem check_c : tail 0 B 0 := by decide +kernel
private theorem check_d : tail 0 B A := by decide +kernel
private theorem check_e : tail B 0 A := by decide +kernel
private theorem check_f : tail B 0 B := by decide +kernel
private theorem check_g : tail B A 0 := by decide +kernel
private theorem check_h : tail B A B := by decide +kernel

-- The first five sites use only 0,A,B. Up to their names these
-- are the eight walks starting with 0,A on the three colours.
private theorem walks :
    ∀ x : Ink, x ≠ A → x ≠ C → ∀ y : Ink, y ≠ x → y ≠ C →
      ∀ v : Ink, v ≠ y → v ≠ C → tail x y v := by
  have next : ∀ s t : Ink, t ≠ s → t ≠ C →
      (s = A → t = 0 ∨ t = B) ∧ (s = B → t = 0 ∨ t = A) ∧ (s = 0 → t = A ∨ t = B) :=
    by decide +kernel
  intro x xa xc y yx yc v vy vc
  rcases (next A x xa xc).1 rfl with rfl|rfl
  · rcases (next 0 y yx yc).2.2 rfl with rfl|rfl
    · rcases (next A v vy vc).1 rfl with rfl|rfl
      · exact check_a
      exact check_b
    rcases (next B v vy vc).2.1 rfl with rfl|rfl
    · exact check_c
    exact check_d
  rcases (next B y yx yc).2.1 rfl with rfl|rfl
  · rcases (next 0 v vy vc).2.2 rfl with rfl|rfl
    · exact check_e
    exact check_f
  rcases (next A v vy vc).1 rfl with rfl|rfl
  · exact check_g
  exact check_h

abbrev five : Fin 5 → I := fun i => i.castSucc.castSucc.castSucc.castSucc

theorem reach {w : W} (adj : Proper w) (a : w 0 = 0) (b : w 1 = A)
    (miss : ∀ i, w (five i) ≠ C) : good w := by
  have eq : ![0,A,w 2,w 3,w 4,w 5,w 6,w 7,w 8] = w := by
    funext l
    fin_cases l
    · exact a.symm
    · exact b.symm
    all_goals rfl
  have h := walks (w 2) ((adj 1).symm.trans_eq b) (miss 2) (w 3) (adj 2).symm
    (miss 3) (w 4) (adj 3).symm (miss 4) (w 5) (adj 4).symm (w 6) (adj 5).symm
    (w 7) (adj 6).symm (w 8) (adj 7).symm ((adj 8).trans_eq a)
  rwa [eq] at h

end FourColor.Augment.Local.Port.Dual.Nine
