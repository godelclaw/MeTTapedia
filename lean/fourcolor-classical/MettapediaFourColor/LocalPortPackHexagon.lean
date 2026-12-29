import MettapediaFourColor.LocalPortPack

/-!
# Reading 6 boundary positions by equality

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

namespace Hexagon

abbrev Admissible (w : Word 6) := Proper w ∧ Full w

def pieces : Fin 6 → Pattern 6 := ![
  ⟨![1,2,3,4,5], .none⟩,
  ⟨![0,1,2,3,5], .none⟩,
  ⟨![0,1,2,4,5], .none⟩,
  ⟨![0,1,3,4,5], .none⟩,
  ⟨![0,2,3,4,5], .none⟩,
  ⟨![0,1,2,3,4], .none⟩]

def tag (w : Word 6) : Fin 20 :=
  if w 0 = w 2 then
    if w 0 = w 4 then
      1
    else
      (if w 1 = w 3 then 0 else (if w 1 = w 4 then 2 else (if w 1 = w 5 then 3 else 4)))
  else
    if w 0 = w 3 then
      (if w 1 = w 4 then 5 else (if w 1 = w 5 then 7 else (if w 2 = w 4 then 6 else 8)))
    else
      if w 0 = w 4 then
        (if w 1 = w 3 then 9 else (if w 1 = w 5 then 13 else (if w 2 = w 5 then 14 else 15)))
      else
        if w 1 = w 3 then
          (if w 1 = w 5 then 11 else (if w 2 = w 4 then 10 else 12))
        else
          (if w 1 = w 4 then (if w 2 = w 5 then 16 else 17) else (if w 1 = w 5 then 18 else 19))

theorem name_change (w : Word 6) (f : Ink → Ink) (h : Function.Bijective f) :
    tag (f ∘ w) = tag w := by
  simp only [tag,Function.comp_apply,h.1.eq_iff]

private def names : Fin 20 → Fin 6 → ℕ := ![
  ![0,1,0,1,2,3],![0,1,0,2,0,3],![0,1,0,2,1,3],![0,1,0,2,3,1],
  ![0,1,0,2,3,2],![0,1,2,0,1,3],![0,1,2,0,2,3],![0,1,2,0,3,1],
  ![0,1,2,0,3,2],![0,1,2,1,0,3],![0,1,2,1,2,3],![0,1,2,1,3,1],
  ![0,1,2,1,3,2],![0,1,2,3,0,1],![0,1,2,3,0,2],![0,1,2,3,0,3],
  ![0,1,2,3,1,2],![0,1,2,3,1,3],![0,1,2,3,2,1],![0,1,2,3,2,3]]

private theorem ordinary : ∀ a2 a3 a4 a5 : Ink, let w : Word 6 := ![0,(0,1),a2,a3,a4,a5]
    Admissible w → ∀ i j, (names (tag w) i = names (tag w) j ↔ w i = w j) := by
  decide +kernel

theorem normalize {w : Word 6} (ok : Admissible w) :
    let t := fix (w 0) (w 1) ∘ w
    Admissible t ∧ ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
  obtain ⟨old,cover,x,y,_⟩ := fixed_word w ok.1 ok.2
  refine ⟨⟨old,cover⟩,?_⟩
  funext i
  fin_cases i
  exacts [x.symm,y.symm,rfl,rfl,rfl,rfl]

theorem faithful (v w : Word 6) (hv : Admissible v) (hw : Admissible w) :
    tag v = tag w ↔ Like v w := by
  have read (u : Word 6) (hu : Admissible u) (i j : Fin 6) :
      names (tag u) i = names (tag u) j ↔ u i = u j := by
    let t := fix (u 0) (u 1) ∘ u
    obtain ⟨ok,same⟩ := normalize hu
    have e := ordinary (t 2) (t 3) (t 4) (t 5)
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

def mask : Fin 20 → ℕ :=
  ![5,11,11,40,45,23,11,52,45,23,18,52,52,18,11,
  5,58,52,58,40]

def accepts (t : Fin 20) (i : Fin 6) := (mask t).testBit i.val

private theorem flags : ∀ a2 a3 a4 a5 : Ink, let w : Word 6 := ![0,(0,1),a2,a3,a4,a5]
    Admissible w → ∀ i, (pieces i).permits w = accepts (tag w) i := by
  decide +kernel

theorem permits {w : Word 6} (ok : Admissible w) (i : Fin 6) :
    (pieces i).permits w = accepts (tag w) i := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨q,same⟩ := normalize ok
  have e := flags (t 2) (t 3) (t 4) (t 5)
  dsimp only at e
  rw [same] at e
  have eq := e q i
  rw [name_change w _ ⟨fix_inj _ _,fix_surj _ _⟩,
    Pattern.same _ ⟨fix_inj _ _,fix_surj _ _⟩] at eq
  exact eq

end Hexagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
