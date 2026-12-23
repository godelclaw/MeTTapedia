import MettapediaFourColor.LocalPortPentagonClose

/-!
# The ten fillings of a pentagon with its end colours fixed

Number the colours so the ends of the five-site window read 0 and 1.
Starting at 01231, interchange the two interior colours between the
indicated sites, even when only one of the two is present there.
The first five moves give 01321. They then repeat with 2 and 3
interchanged. The two bounding sites have singleton colours.

This file checks the five-site words. The disk argument supplies
the actual component realizing each move.
-/
namespace FourColor.Augment.Local.Port.Dual.Ten
open Mettapedia.GraphTheory.FourColor RimWord
set_option synthInstance.maxSize 4096

abbrev Name := Fin 4
abbrev Site := Fin 5
abbrev Phase := Fin 10
abbrev Palette := Name ≃ Ink

def row (t : Phase) : Site → Name :=
  let v : Fin 5 → Site → Name :=
    ![![0,1,2,3,1], ![0,2,1,3,1], ![0,2,0,3,1], ![0,2,3,0,1], ![0,2,3,2,1]]
  let w := v ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩
  if t.val < 5 then w else Equiv.swap 2 3 ∘ w

def paint (e : Palette) (t : Phase) : Word 5 := e ∘ row t

abbrev valid (w : Word 5) := Proper w ∧ Function.Surjective w

abbrev only (w : Site → Name) (i : Site) := ∀ t, w t = w i → t = i

abbrev change (w v : Site → Name) (i j l : Site) :=
  i < j ∧ j < l ∧ only w i ∧ only w l ∧ ∀ t,
    if i < t ∧ t < l then
      (t = j ∨ (t = j+1 ∧ w j ≠ w t)) ∧ v t ≠ w t ∧ v t ≠ w i ∧ v t ≠ w l
    else v t = w t

def left (t : Phase) : Site := ![0,1,1,2,0] ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩
def root (t : Phase) : Site := ![1,2,2,3,1] ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩
def right (t : Phase) : Site := ![3,3,4,4,2] ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩

theorem rule : ∀ t, change (row t) (row (t+1)) (left t) (root t) (right t) := by
  decide +kernel

theorem proper : ∀ t, (∀ i, row t i ≠ row t (i+1)) ∧ Function.Surjective (row t) ∧
    row t 0 = 0 ∧ row t 4 = 1 := by
  decide +kernel

theorem different : ∀ t u, (∀ i, row t i = row u i) → t = u := by
  decide +kernel

theorem filling (e : Palette) (t : Phase) : valid (paint e t) ∧
    paint e t 0 = e 0 ∧ paint e t 4 = e 1 := by
  obtain ⟨h,s,l,r⟩ := proper t
  exact ⟨⟨fun i => e.injective.ne (h i),e.surjective.comp s⟩,congrArg e l,congrArg e r⟩

theorem injective (e : Palette) : Function.Injective (paint e) :=
  fun i j h => different i j fun l => e.injective (congrFun h l)

private theorem list : ∀ a b c : Name, let w := (![0,a,b,c,1] : Site → Name)
    (∀ i, w i ≠ w (i+1)) → Function.Surjective w → ∃ t, ∀ i, w i = row t i := by
  decide +kernel

theorem read (e : Palette) {w : Word 5} (ok : valid w) (a : w 0 = e 0) (b : w 4 = e 1) :
    ∃ t, w = paint e t := by
  let v := e.symm ∘ w
  have eq : ![0,v 1,v 2,v 3,1] = v := by
    funext j
    fin_cases j
    · exact (e.symm_apply_eq.mpr a).symm
    · rfl
    · rfl
    · rfl
    exact (e.symm_apply_eq.mpr b).symm
  have h := list (v 1) (v 2) (v 3)
  dsimp only at h
  rw [eq] at h
  obtain ⟨t,h⟩ := h (fun i => e.symm.injective.ne (ok.1 i)) (e.symm.surjective.comp ok.2)
  exact ⟨t,funext fun i => e.symm_apply_eq.mp (h i)⟩

theorem names (x y : Ink) (ne : x ≠ y) : ∃ e : Palette, e 0 = x ∧ e 1 = y := by
  let u : Palette := Fintype.equivOfCardEq (by decide)
  let v := u.trans (Equiv.swap (u 0) x)
  have f : v 0 = x := Equiv.swap_apply_left _ _
  have g : v 1 ≠ x := (v.injective.ne (by decide : (1 : Name) ≠ 0)).trans_eq f
  refine ⟨v.trans (Equiv.swap (v 1) y),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,f,Equiv.swap_apply_of_ne_of_ne g.symm ne]

end FourColor.Augment.Local.Port.Dual.Ten
