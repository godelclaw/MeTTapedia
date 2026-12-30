import MettapediaFourColor.LocalPortLoomChains

/-!
# Relabelling a shift on a four-colour class
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

abbrev Colour := Fin 4
abbrev Axis := Fin 3

/-- Which letter is matched to 3 by a fixed nonzero shift. -/
def mate (h : Axis) : Colour → Colour :=
  ![![3,2,1,0], ![2,3,0,1], ![1,0,3,2]] h

def mainPair (h : Axis) (x : Colour) : Bool :=
  x == 3 || x == h.castSucc

theorem pair_kept : ∀ h x, mainPair h (mate h x) = mainPair h x := by decide +kernel

theorem direction {g : Colour → Ink} (inj : Function.Injective g) {s : Ink} (nz : s ≠ 0) :
    ∃ h, ∀ i, g (mate h i) = g i + s := by
  have split : ∀ a b c d t : Ink, t ≠ 0 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ h, ∀ i : Fin 4, ![a,b,c,d] (mate h i) = ![a,b,c,d] i + t := by
    decide +kernel
  have distinct : ∀ {i j : Colour}, i ≠ j → g i ≠ g j := fun e f => e (inj f)
  have f : ![g 0,g 1,g 2,g 3] = g := by funext i; fin_cases i <;> rfl
  have r := split (g 0) (g 1) (g 2) (g 3) s nz (distinct (by decide)) (distinct (by decide))
    (distinct (by decide)) (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
  rwa [f] at r

variable {V : Type} {h : Axis} {s d e f : Ink} {g : Colour → Ink}

def adjust (h : Axis) (d e : Ink) (g : Colour → Ink) (x : Colour) :=
  g x + if mainPair h x then d else e

theorem adjust_inj (inj : Function.Injective g) (ax : ∀ a, g (mate h a) = g a + s)
    (hd : d = 0 ∨ d = s) (he : e = 0 ∨ e = s) :
    Function.Injective (adjust h d e g) := by
  intro i j w
  unfold adjust at w
  by_cases a : mainPair h i = mainPair h j
  · rw [a] at w
    exact inj (add_right_cancel w)
  have b : g i = g j ∨ g i + s = g j := by
    split_ifs at w <;>
      exact (show ∀ x y v z t : Ink, (v = 0 ∨ v = t) → (z = 0 ∨ z = t) →
        x + v = y + z → x = y ∨ x + t = y by decide +kernel)
        _ _ _ _ s (by assumption) (by assumption) w
  rcases b with b|b
  · exact inj b
  · exact (a ((pair_kept h i).symm.trans (congrArg (mainPair h) (inj ((ax i).trans b))))).elim

def Within (h : Axis) (t u : V → Colour) : Prop :=
  ∀ i, t i ≠ u i → mainPair h (t i) = false ∧ mate h (t i) = u i

def mark (h : Axis) (t u : V → Colour) (i : V) : Fin 3 :=
  if mainPair h (t i) then 0 else if t i = u i then 1 else 2

def Represents (t : V → Colour) (p : V → Ink) :=
  ∃ g : Colour → Ink, Function.Injective g ∧ p = g ∘ t

/-- If only one of the two pairs can split, and that pair has at most
two components, one change of row plus a global permutation suffices. -/
theorem classify {t u : V → Colour} {q : V → Ink}
    (inj : Function.Injective g) (ax : ∀ a, g (mate h a) = g a + s)
    (within : Within h t u) (hd : d = 0 ∨ d = s)
    (he : e = 0 ∨ e = s) (hf : f = 0 ∨ f = s)
    (values : ∀ i, diff (g ∘ t) q i = ![d, e, f] (mark h t u i)) :
    Represents t q ∨ Represents u q := by
  have expr (i : V) : q i = g (t i) + ![d, e, f] (mark h t u i) := by
    rw [← values]
    exact (show ∀ x y : Ink, y = x + (x + y) by decide +kernel) _ _
  have stable (i : V) (w : t i = u i) :
      q i = adjust h d e g (t i) := by
    rw [expr, mark, ite_eq_left w, adjust]
    split <;> rfl
  by_cases fixed : e = f
  · left
    refine ⟨adjust h d e g,adjust_inj inj ax hd he,?_⟩
    funext i
    by_cases w : t i = u i
    · exact stable i w
    · rw [expr, mark, ite_eq_right w, ← fixed]
      simp only [Function.comp_apply, adjust]
      split <;> rfl
  · right
    refine ⟨adjust h d e g,adjust_inj inj ax hd he,?_⟩
    funext i
    by_cases w : t i = u i
    · simp only [Function.comp_apply, ← w]; exact stable i w
    · obtain ⟨side,b⟩ := within i w
      rw [expr,mark,ite_eq_right w]
      simp only [Function.comp_apply,adjust,side,Bool.false_eq_true,↓reduceIte,← b,pair_kept,ax]
      exact (show ∀ a v z t : Ink, (v = 0 ∨ v = t) → (z = 0 ∨ z = t) →
        v ≠ z → a + z = a + t + v by decide +kernel) _ _ _ _ he hf fixed

end
end FourColor.Augment.Local.Port.Vertex.Loom
