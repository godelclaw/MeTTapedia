import MettapediaFourColor.LocalPortPack

/-!
# Reading 7 boundary positions by equality

The binary mask records the patterns realized by a word.
The checks below derive it from the pentagon readings and extra links.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Heptagon

abbrev Admissible (w : Word 7) := Proper w ∧ Full w ∧ uniqueAt w 0 = 0

def pieces : Fin 11 → Pattern 7 := ![
  ⟨![2,3,4,5,6], .fold 0 2⟩,
  ⟨![2,3,4,5,6], .fold 1 6⟩,
  ⟨![2,3,4,5,6], .edge 1 6⟩,
  ⟨![2,3,4,5,6], .edge 0 2⟩,
  ⟨![1,2,3,4,5], .fold 0 5⟩,
  ⟨![1,2,3,4,5], .edge 0 5⟩,
  ⟨![1,2,3,4,6], .none⟩,
  ⟨![1,2,3,5,6], .none⟩,
  ⟨![1,2,4,5,6], .none⟩,
  ⟨![1,3,4,5,6], .none⟩,
  ⟨![1,2,3,4,5], .edge 1 6⟩]

def tag (w : Word 7) : Fin 55 :=
  if w 0 = w 2 then
    if w 0 = w 4 then
      if w 1 = w 3 then
        0
      else
        (if w 1 = w 5 then 5 else (if w 1 = w 6 then 7 else (if w 3 = w 5 then 6 else 8)))
    else
      if w 0 = w 5 then
        if w 1 = w 3 then
          1
        else
          (if w 1 = w 4 then 9 else (if w 1 = w 6 then 13 else (if w 3 = w 6 then 14 else 15)))
      else
        if w 3 = w 5 then
          (if w 1 = w 3 then 2 else (if w 1 = w 4 then 10 else (if w 1 = w 6 then 18 else 19)))
        else
          if w 3 = w 6 then
            (if w 1 = w 3 then 3 else (if w 1 = w 4 then 12 else 16))
          else
            (if w 1 = w 3 then 4 else (if w 1 = w 4 then 11 else 17))
  else
    if w 0 = w 3 then
      if w 0 = w 5 then
        if w 1 = w 4 then
          20
        else
          (if w 1 = w 6 then 28 else (if w 2 = w 4 then 24 else (if w 2 = w 6 then 29 else 30)))
      else
        if w 4 = w 6 then
          (if w 1 = w 4 then 22 else (if w 1 = w 5 then 32 else (if w 2 = w 4 then 27 else 34)))
        else
          if w 1 = w 4 then
            (if w 2 = w 5 then 21 else 23)
          else
            (if w 1 = w 5 then (if w 2 = w 4 then 25 else 31) else (if w 2 = w 4 then 26 else 33))
    else
      if w 0 = w 4 then
        if w 1 = w 3 then
          (if w 1 = w 5 then 35 else (if w 1 = w 6 then 37 else (if w 2 = w 5 then 36 else 38)))
        else
          if w 1 = w 5 then
            (if w 2 = w 6 then 43 else 44)
          else
            (if w 1 = w 6 then (if w 2 = w 5 then 45 else 47) else (if w 2 = w 5 then 46 else 48))
      else
        if w 1 = w 3 then
          (if w 1 = w 6 then 40 else (if w 2 = w 4 then 39 else (if w 2 = w 6 then 41 else 42)))
        else
          if w 1 = w 4 then
            (if w 1 = w 6 then 49 else (if w 2 = w 6 then 50 else 51))
          else
            (if w 1 = w 6 then 52 else (if w 2 = w 6 then 53 else 54))

theorem name_change (w : Word 7) (f : Ink → Ink) (h : Function.Bijective f) :
    tag (f ∘ w) = tag w := by
  simp only [tag,Function.comp_apply,h.1.eq_iff]

private def names : Fin 55 → Fin 7 → ℕ := ![
  ![0,1,0,1,0,2,3],![0,1,0,1,2,0,3],![0,1,0,1,2,1,3],![0,1,0,1,2,3,1],
  ![0,1,0,1,2,3,2],![0,1,0,2,0,1,3],![0,1,0,2,0,2,3],![0,1,0,2,0,3,1],
  ![0,1,0,2,0,3,2],![0,1,0,2,1,0,3],![0,1,0,2,1,2,3],![0,1,0,2,1,3,1],
  ![0,1,0,2,1,3,2],![0,1,0,2,3,0,1],![0,1,0,2,3,0,2],![0,1,0,2,3,0,3],
  ![0,1,0,2,3,1,2],![0,1,0,2,3,1,3],![0,1,0,2,3,2,1],![0,1,0,2,3,2,3],
  ![0,1,2,0,1,0,3],![0,1,2,0,1,2,3],![0,1,2,0,1,3,1],![0,1,2,0,1,3,2],
  ![0,1,2,0,2,0,3],![0,1,2,0,2,1,3],![0,1,2,0,2,3,1],![0,1,2,0,2,3,2],
  ![0,1,2,0,3,0,1],![0,1,2,0,3,0,2],![0,1,2,0,3,0,3],![0,1,2,0,3,1,2],
  ![0,1,2,0,3,1,3],![0,1,2,0,3,2,1],![0,1,2,0,3,2,3],![0,1,2,1,0,1,3],
  ![0,1,2,1,0,2,3],![0,1,2,1,0,3,1],![0,1,2,1,0,3,2],![0,1,2,1,2,0,3],
  ![0,1,2,1,3,0,1],![0,1,2,1,3,0,2],![0,1,2,1,3,0,3],![0,1,2,3,0,1,2],
  ![0,1,2,3,0,1,3],![0,1,2,3,0,2,1],![0,1,2,3,0,2,3],![0,1,2,3,0,3,1],
  ![0,1,2,3,0,3,2],![0,1,2,3,1,0,1],![0,1,2,3,1,0,2],![0,1,2,3,1,0,3],
  ![0,1,2,3,2,0,1],![0,1,2,3,2,0,2],![0,1,2,3,2,0,3]]

private theorem ordinary : ∀ a2 a3 a4 a5 a6 : Ink, let w : Word 7 := ![0,(0,1),a2,a3,a4,a5,a6]
    Admissible w → ∀ i j, (names (tag w) i = names (tag w) j ↔ w i = w j) := by
  decide +kernel

theorem normalize {w : Word 7} (ok : Admissible w) :
    let t := fix (w 0) (w 1) ∘ w
    Admissible t ∧ ![0,(0,1),t 2,t 3,t 4,t 5,t 6] = t := by
  obtain ⟨old,cover,x,y,eq⟩ := fixed_word w ok.1 ok.2.1
  refine ⟨⟨old,cover,(eq 0).trans ok.2.2⟩,?_⟩
  funext i
  fin_cases i
  exacts [x.symm,y.symm,rfl,rfl,rfl,rfl,rfl]

theorem faithful (v w : Word 7) (hv : Admissible v) (hw : Admissible w) :
    tag v = tag w ↔ Like v w := by
  have read (u : Word 7) (hu : Admissible u) (i j : Fin 7) :
      names (tag u) i = names (tag u) j ↔ u i = u j := by
    let t := fix (u 0) (u 1) ∘ u
    obtain ⟨ok,same⟩ := normalize hu
    have e := ordinary (t 2) (t 3) (t 4) (t 5) (t 6)
    dsimp only at e
    rw [same] at e
    have eq := e ok i j
    rw [name_change u _ ⟨fix_inj _ _,fix_surj _ _⟩] at eq
    exact eq.trans (fix_inj _ _).eq_iff
  constructor
  · intro eq i j
    rw [← read v hv i j,eq,read w hw i j]
  intro eq
  simp only [tag,eq]

def mask : Fin 55 → ℕ :=
  ![133,325,325,35,1445,709,576,35,1696,709,325,35,1445,19,1872,
  1680,325,133,35,1312,332,716,42,1696,576,716,42,1696,26,1872,
  1296,576,140,42,1696,332,332,42,1312,140,26,1296,1436,576,332,
  42,1888,42,1888,26,1680,1436,26,1680,1680]

def accepts (t : Fin 55) (i : Fin 11) := (mask t).testBit i.val

private theorem flags : ∀ a2 a3 a4 a5 a6 : Ink, let w : Word 7 := ![0,(0,1),a2,a3,a4,a5,a6]
    Admissible w → ∀ i, (pieces i).permits w = accepts (tag w) i := by
  decide +kernel

theorem permits {w : Word 7} (ok : Admissible w) (i : Fin 11) :
    (pieces i).permits w = accepts (tag w) i := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨q,same⟩ := normalize ok
  have e := flags (t 2) (t 3) (t 4) (t 5) (t 6)
  dsimp only at e
  rw [same] at e
  have eq := e q i
  rw [name_change w _ ⟨fix_inj _ _,fix_surj _ _⟩,
    Pattern.same _ ⟨fix_inj _ _,fix_surj _ _⟩] at eq
  exact eq

end Heptagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
