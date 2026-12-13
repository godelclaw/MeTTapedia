import MettapediaFourColor.FiveRingChallenges

/-!
# The middle row as a symbolic construction in the Boolean fragment

The four palette slots contain distinct but otherwise arbitrary colours.
Two further slots select one of sixteen contacts. Fifteen contacts cover
the middle rim and both of its edges to each input column. The sixteenth
repeats the first. A model would force equal colours at the selected edge.
-/
namespace FourColor.FiveRingCodes
open FiveCylinder FiveBandPalette FiveRingReturn

def glyph (i : Colour) : Slot := (0,⟨i.val,by omega⟩)
def palette : Bans := each fun i : Colour => each fun j : Colour =>
  if i = j then [] else edge (glyph i) (glyph j)

def front : Column → Slot := ![glyph 0, glyph 1, glyph 0, glyph 1, glyph 2]
def bridge : Column → Slot := ![glyph 2, glyph 3, glyph 2, glyph 0, glyph 1]

def contact (s t : Colour) : Slot × Slot :=
  let n := 4*s.val+t.val
  let j : Column := ⟨n%5,by omega⟩
  (bridge j, if n/5 = 1 then front j else if n/5 = 2 then front (j+1) else bridge (j+1))

def fault : Bans := each fun s : Colour => each fun t : Colour =>
  each fun x : Colour => each fun y : Colour =>
  if x = y then [] else
    [[((1,0),s),((1,1),t),((contact s t).1,x),((contact s t).2,y)]]

def buildFault : Bans := palette ++ fault

theorem build_iff (F : Field) : legal F buildFault ↔
    Function.Injective (F ∘ glyph) ∧
    F (contact (F (1,0)) (F (1,1))).1 = F (contact (F (1,0)) (F (1,1))).2 := by
  rw [buildFault,both]
  apply and_congr
  · simp only [palette,allIndices]
    constructor
    · intro h i j eq
      by_contra ne
      exact (diff F _ _).mp (by simpa only [ite_eq_right ne] using h i j) eq
    · intro h i j
      split
      · simp [legal]
      · exact (diff F _ _).mpr (fun e => by apply_assumption; exact h e)
  · simp only [fault,allIndices]
    constructor
    · intro h
      by_contra ne
      have bad := h (F (1,0)) (F (1,1)) (F (contact (F (1,0)) (F (1,1))).1)
        (F (contact (F (1,0)) (F (1,1))).2)
      simp only [ite_eq_right ne,single,reject_cons,reject_nil,ne_eq,not_true_eq_false,
        or_self] at bad
    · intro h i j x y
      split
      · simp [legal]
      · simp only [single,reject_cons,reject_nil,or_false]
        by_contra! e
        have u := e.1
        have v := e.2.1
        rw [u,v] at h
        exact absurd (e.2.2.1.symm.trans (h.trans e.2.2.2)) (by assumption)

theorem complete_contacts (F : Field) :
    (∀ s t, F (contact s t).1 ≠ F (contact s t).2) ↔
    rim (F ∘ bridge) ∧ ∀ i, F (bridge i) ≠ F (front i) ∧ F (bridge i) ≠ F (front (i+1)) := by
  constructor
  · intro h
    constructor
    · intro i
      fin_cases i
      · exact h 0 0
      · exact h 0 1
      · exact h 0 2
      · exact h 0 3
      · exact h 1 0
    intro i
    fin_cases i
    · exact ⟨h 1 1,h 2 2⟩
    · exact ⟨h 1 2,h 2 3⟩
    · exact ⟨h 1 3,h 3 0⟩
    · exact ⟨h 2 0,h 3 1⟩
    · exact ⟨h 2 1,h 3 2⟩
  · rintro ⟨around,h⟩ s t
    unfold contact
    dsimp only
    split_ifs
    · exact (h _).1
    · exact (h _).2
    · exact around _

theorem refute_build : Refuted buildFault := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,h⟩
  obtain ⟨distinct,bad⟩ := (build_iff F).mp h
  have good : ∀ s t, (contact s t).1 ≠ (contact s t).2 := by decide +kernel
  have separated : ∀ s t, F (contact s t).1 ≠ F (contact s t).2 := by
    intro s t same
    have names : ∀ i j, ∃ u v, contact i j = (glyph u,glyph v) := by decide +kernel
    obtain ⟨u,v,e⟩ := names s t
    rw [e] at same
    have eq : u = v := distinct same
    exact good s t (by rw [e,eq])
  exact separated _ _ bad

end FourColor.FiveRingCodes
