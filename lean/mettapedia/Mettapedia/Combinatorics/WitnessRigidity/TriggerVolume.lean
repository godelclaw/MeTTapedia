import Mettapedia.Combinatorics.WitnessRigidity.TriggerProfile

/-!
# Counting words allowed by a hereditary test on the profile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

variable [Fintype I] {f : Pair I → Pair I}

def fiber (S : Finset I) := univ.filter fun x => active x = S

def paint (S T : Finset I) : Pair I :=
  fun i => if i ∈ S then some true else if i ∈ T then some false else none

theorem painted (S T : Finset I) : active (paint S T) = S := by
  ext i
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [mem_active,paint,h,k]

def passive (x : Pair I) := univ.filter fun i => x i = some false

theorem disjoint (x : Pair I) : passive x ⊆ (active x)ᶜ := by
  intro i hi
  simp [mem_active,(mem_filter.mp hi).2]

theorem paint_pair (x : Pair I) : paint (active x) (passive x) = x := by
  funext i
  cases h : x i with
  | none => simp [paint,passive,mem_active,h]
  | some b => cases b <;> simp [paint,passive,mem_active,h]

theorem passive_paint (ht : T ⊆ Sᶜ) : passive (paint S T) = T := by
  ext i
  rw [passive,mem_filter]
  by_cases hi : i ∈ T
  · simp [paint,hi,mem_compl.mp (ht hi)]
  by_cases hj : i ∈ S <;> simp [paint,hi,hj]

theorem fiber_card (S : Finset I) :
    (fiber S).card = 2^(Fintype.card I - S.card) := by
  rw [← card_compl,← card_powerset]
  have he : fiber S = Sᶜ.powerset.image (paint S) := by
    ext x
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image,mem_powerset]
    constructor
    · rintro rfl
      exact ⟨_,disjoint x,paint_pair x⟩
    rintro ⟨T,_,rfl⟩
    exact painted _ _
  rw [he]
  refine card_image_iff.mpr fun T ht U hu h => ?_
  exact (passive_paint (mem_powerset.mp ht)).symm.trans
    ((congrArg passive h).trans (passive_paint (mem_powerset.mp hu)))

def allowed (P : Finset (Finset I) → Prop) :=
  univ.filter fun x => P (active x).powerset

def volume (P : Finset (Finset I) → Prop) :=
  ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => P S.powerset),
    2^(Fintype.card I - S.card)

theorem allowed_card (P : Finset (Finset I) → Prop) :
    (allowed P).card = volume P := by
  let L := (univ : Finset (Finset I)).filter fun S => P S.powerset
  have he : ∀ x ∈ allowed P, active x ∈ L :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  rw [card_eq_sum_card_fiberwise (f := active) he]
  refine sum_congr rfl fun S hs => ?_
  have h := (mem_filter.mp hs).2
  rw [← fiber_card]
  congr 1
  ext x
  by_cases hx : active x = S <;> simp [allowed,fiber,hx,h]


end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
