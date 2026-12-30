import MettapediaFourColor.LocalPortSwirlGraph
import MettapediaFourColor.LocalPortSpinRead

/-!
# Four colourings away from the pole
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

def join (a b c : ℕ) := (a <<< 608) + (b <<< 304) + c

def panel : Fin 4 → ℕ := ![
  join 0x002013230123020110232010131323003121303212101320302120303232113121310132121
       0x0020320320130323312131013212101203023201030320312101323212131103232101303202
       0x2310102321210133023213103023210101020210101022132032132132033203203203203201,
  join 0x012013230123021001232010131323113121303212010320302120303232003121310132120
       0x1120320320130323312131013212010203023201031321312101323202030103232101313212
       0x2310102320201033023213013123200101020201010122132032132032133203203203203201,
  join 0x012023230123012001232010232313113121303121020320302120303132003121310131210
       0x1120320320230323312131013121010203023202032321312101313101030203232102323121
       0x1310102310102033023213023213100101020101020212132032132032133203203203203201,
  join 0x013023320123012001323010232313112131303121030230202120302123002121310121310
       0x1130320320320323212131012131010303023203023231212101312101020303232103232131
       0x1210102310102023023213023213100101020101020212132032132032133203203203203201]

def before (i : Fin 4) (x : Pt) : Ink := Spin.readDigit (panel i) (226 - x.val)

def after (i : Fin 4) : Pt → Ink :=
  if i = 3 then before 0 ∘ shift else before (i+1)

def prior (i : Fin 4) : Pt → Ink :=
  if i = 0 then before 3 ∘ shift.symm else before (i-1)

def atRim (j : Fin 4) (i : Fin 5) : Pt := site (i + 3 * Fin.ofNat 5 j.val)
def change (j : Fin 4) := before j (atRim j 0) + before j (atRim j 3)

theorem complete (j : Fin 4) : Spin.Full Rim (before j) := by
  have t : ∀ i c, ∃ l, before i (site l) = c := by decide +kernel
  intro c
  obtain ⟨i,h⟩ := t j c
  exact ⟨_,⟨i,rfl⟩,h⟩

set_option maxRecDepth 8192 in
theorem checked : ∀ i, (core ++ options).all (fun e =>
    decide (before i e.1 ≠ before i e.2)) = true := by decide +kernel

theorem proper (h : Bounds H) (i : Fin 4) : Vertex.Proper H (before i) := by
  have on {x y : Pt} (a : (x,y) ∈ core ++ options) : before i x ≠ before i y :=
    of_decide_eq_true (List.all_eq_true.mp (checked i) _ a)
  intro x y e
  rcases h.upper e with (k|k)|(k|k)
  · exact on (List.mem_append_left _ k)
  · exact (on (List.mem_append_left _ k)).symm
  · exact on (List.mem_append_right _ k)
  · exact (on (List.mem_append_right _ k)).symm

theorem changed : ∀ i, change i ≠ 0 ∧
    ∀ x, before i x = after i x ∨ before i x + change i = after i x := by decide +kernel

theorem round (h : Bounds H) (i : Fin 4) : Phase H (before i) (after i) (change i) := by
  refine ⟨(changed i).1,?_,(changed i).2⟩
  unfold after
  split
  · intro x y e
    have d : (pull shift.symm H).Adj (shift x) (shift y) := by
      change H.Adj (shift.symm (shift x)) (shift.symm (shift y))
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact e
    exact proper h.backward 0 d
  exact proper h _


end
end FourColor.Augment.Local.Port.Vertex.Swirl
