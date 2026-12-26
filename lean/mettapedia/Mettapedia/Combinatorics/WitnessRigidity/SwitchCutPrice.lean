import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutTrace
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitRank

/-!
# Width, communication rank and attainable traces

The same representatives certify a lower bound with arbitrary prices.
For continuation-independent prices on a chain the rank bound matches.
Shared state in a sparse network is charged only when reachable.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical
open Priced

variable {I E T K : Type*} [DecidableEq I]
  {P : (I → E) → Prop} {s : Finset I} {τ : (I → E) → T}
variable [Fintype I] [Fintype E] {D : Type*}

theorem Separates.lower (h : Separates P s τ) [Preorder D]
    (p : (I → E) → (I → E) → D) :
    (traces P τ).card ≤ width (accepts P s) p univ := by
  let r := pick P τ
  have inj : Function.Injective r := by
    intro x y e
    exact (h.diag x y).mp (show accepts P s (r x) (r y) by
      rw [e]; exact (h.diag y y).mpr rfl)
  let d := univ.image r
  have size : d.card = (traces P τ).card := by
    unfold d
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
  have privateRows : Private (accepts P s) p d := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    refine ⟨r x,(h.diag x x).mpr rfl,?_⟩
    intro v hv ok _
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact congrArg r ((h.diag y x).mp ok)
  exact size.symm.le.trans (card_le_width (subset_univ _) privateRows)

theorem Separates.width_eq (h : Separates P s τ) [LinearOrder D] (p : (I → E) → D) :
    width (accepts P s) (fixed p) univ = (traces P τ).card := by
  have fit : SpokeFit.Fits (accepts P s) (cut (indicator ℚ P) s) := by
    intro x y
    simp [cut,indicator,accepts]
  exact le_antisymm ((SpokeFit.ordered_bound fit p).trans_eq (h.rank ℚ)) (h.lower _)

theorem Separates.cut_eq_width (h : Separates P s τ) [LinearOrder D]
    (K : Type*) [Field K] (p : (I → E) → D) :
    (cut (indicator K P) s).rank = width (accepts P s) (fixed p) univ :=
  (h.rank K).trans (h.width_eq p).symm

theorem rank_sum {τ : Finset I → (I → E) → T}
    (h : ∀ s, Separates P s (τ s)) (K : Type*) [Field K] :
    (evaluate (indicator K P) (grid K) (grid K)).rank = ∑ s, (traces P (τ s)).card := by
  rw [attained]
  exact sum_congr rfl fun s _ => (h s).rank K

theorem width_sum {τ : Finset I → (I → E) → T}
    (h : ∀ s, Separates P s (τ s)) [LinearOrder D] (K : Type*) [Field K]
    (p : Finset I → (I → E) → D) :
    (evaluate (indicator K P) (grid K) (grid K)).rank =
      ∑ s, width (accepts P s) (fixed (p s)) univ := by
  rw [attained]
  exact sum_congr rfl fun s _ => (h s).cut_eq_width K _

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
