import Mettapedia.Combinatorics.WitnessRigidity.TriggerObstruction
import Mettapedia.Combinatorics.WitnessRigidity.TriggerSizes

/-!
# Domination of the entire missed-label set by the full column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

variable [Fintype I] {f : Pair I → Pair I}

theorem permutation (X : Finset (Pair I)) : ∃ σ : Equiv.Perm (Pair I),
    ∀ x ∈ X, active (σ x) ⊆ active x ∧ (active (σ x)).powerset ⊆ profile X x := by
  obtain ⟨f,hf,h⟩ := compression X
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_extending_pair (fun x : X => x.val)
    (fun x => f x.val) Subtype.val_injective
    (fun x y h => Subtype.ext (hf x.property y.property h))
  refine ⟨σ,fun x hx => ?_⟩
  rw [show σ x = f x from he ⟨x,hx⟩]
  exact h x hx

variable {E : Type} [Fintype E] {r : ℕ}

theorem single_cross {a d : Setting E r} {i : Site E r} (h : cross a d = {i}) :
    Single a (center d) i.1 := by
  obtain ⟨ha,hd⟩ := mem_cross.mp (h.symm ▸ mem_singleton_self i : i ∈ cross a d)
  refine ⟨i,rfl,⟨ha,by simp [center,hd]⟩,?_⟩
  intro j hj
  apply mem_singleton.mp
  rw [← h]
  exact mem_cross.mpr ⟨hj.1,of_decide_eq_true hj.2⟩

/-- The permutation can depend on the column. Off the event of center
membership the missed-label set is empty by definition. -/
theorem dominate (F : Column E r) :
    ∃ σ : Equiv.Perm (Setting E r), ∀ a, missing F a ⊆ missing univ (σ a) := by
  let X := univ.filter (fun a : Setting E r => center a ∈ F)
  obtain ⟨σ,h⟩ := permutation X
  refine ⟨σ,?_⟩
  intro a e he
  obtain ⟨hd,hf⟩ := mem_missing.mp he
  refine mem_missing.mpr ⟨mem_univ _,?_⟩
  rintro ⟨y,_,i,rfl,hi,_⟩
  have ha : a ∈ X := mem_filter.mpr ⟨mem_univ _,hd⟩
  obtain ⟨d,hD,_,hc⟩ := mem_profile.mp ((h a ha).2
    (mem_powerset.mpr (singleton_subset_iff.mpr (mem_active.mpr hi.1))))
  exact hf ⟨_,(mem_filter.mp hD).2,single_cross hc⟩

theorem rising (F : Column E r) (P : Finset E → Prop) (h : Monotone P) :
    (univ.filter fun a => P (missing F a)).card ≤
      (univ.filter fun a : Setting E r => P (missing univ a)).card := by
  obtain ⟨σ,he⟩ := dominate F
  exact card_le_card_of_injOn σ
    (fun a ha => mem_filter.mpr ⟨mem_univ _,h (he a) (mem_filter.mp ha).2⟩)
    σ.injective.injOn

theorem payoff (F : Column E r) (p : Finset E → ℝ) (h : Monotone p) :
    (∑ a, p (missing F a)) ≤ ∑ a : Setting E r, p (missing univ a) := by
  obtain ⟨σ,he⟩ := dominate F
  rw [← Equiv.sum_comp σ (fun a => p (missing univ a))]
  exact sum_le_sum fun a _ => h (he a)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
