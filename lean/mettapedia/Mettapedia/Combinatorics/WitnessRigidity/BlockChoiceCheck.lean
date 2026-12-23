import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceModel
import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceRead

/-!
# One adaptive check per position
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
def rest (w : J × B) : Finset (Site J B) :=
  ((univ.erase w.2).image fun b => Sum.inr (w.1,b))

def checkName (w : J × B) : Strategy (Site J B) Bool :=
  .ask (.inr w) fun own =>
    if own then panel (rest w) (fun y => decide (∀ b ≠ w.2, y (.inr (w.1,b)) = true))
    else .ask (.inl ()) (fun c => .stop c)

omit [Fintype J] in
theorem check_ok (x : Data J B) (w : J × B) :
    answer (checkName w) x = true ↔ ok x w := by
  rcases w with ⟨j,b⟩
  cases h : x (.inr (j,b)) with
  | false =>
    have hh : ¬live x j := fun hv => by simpa [h] using hv b
    simp [answer,checkName,run,h,ok,hh]
  | true =>
    simp [answer,checkName,run,h,panel_run,ok,live]
    constructor
    · intro he a
      by_cases ha : a = b
      · exact ha.symm ▸ h
      have hm : Sum.inr (j,a) ∈ rest (j,b) := by simp [rest,ha]
      simpa [pad,hm] using he a ha
    intro he a ha
    have hm : Sum.inr (j,a) ∈ rest (j,b) := by simp [rest,ha]
    simp [pad,hm,he]

omit [Fintype J] in
theorem check_width (h : 2 ≤ Fintype.card B) :
    Checks (ok (J := J) (B := B)) checkName (Fintype.card B) := by
  intro x w
  refine ⟨check_ok x w,?_⟩
  have hh : (rest w).card ≤ Fintype.card B - 1 :=
    card_image_le.trans (by simp)
  cases he : x (.inr w) <;> simp [paid,checkName,run,panel_run,he] <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
