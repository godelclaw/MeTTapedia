import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetWindow

/-!
# Counting essential inputs separately on disjoint coordinate slices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S U : Pool X} {P : Pool Y} {e : Y → X} {π : X → Y}
    {f : X → Bool} {B : Block Y}

theorem mem_raw {w : X → Bool} (h : w ∈ start S) (hv : Varies w) : w ∈ S :=
  (mem_union.mp h).resolve_right (fun hc => constant_iff.mpr hc hv)

theorem live_sub (e : Y → X) (U : Pool X) : live e U ⊆ live id U := by
  intro w hw
  obtain ⟨hw,hv⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,Varies.of_comp hv⟩

/-- All signals that vary along this section come from its indicated axis. -/
def Axis (S : Pool X) (P : Pool Y) (e : Y → X) (π : X → Y) :=
  ∀ w ∈ S, Varies (w ∘ e) → w ∘ e ∈ P ∧ w = (w ∘ e) ∘ π

theorem Axis.inputs (a : Axis S P e π) : pull e (start S) ⊆ start P := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    by_cases h : Varies (w ∘ e)
    · exact mem_union_left _ (a w (mem_raw hw h.of_comp) h).1
    exact mem_union_right _ (constant_iff.mp h)
  exact mem_union_right _ hv

theorem Axis.observed (a : Axis S P e π) {w : X → Bool} (hw : w ∈ live e (start S)) :
    w ∘ e ∈ P ∧ w = (w ∘ e) ∘ π := by
  obtain ⟨hw,hv⟩ := mem_filter.mp hw
  exact a w (mem_raw hw hv.of_comp) hv

theorem Axis.bound (a : Axis S P e π) : (live e (start S)).card ≤ P.card := by
  apply card_le_card_of_injOn (fun w => w ∘ e)
  · exact fun _ hw => (a.observed hw).1
  · intro w hw v hv he
    exact (a.observed hw).2.trans ((congrArg (fun p => p ∘ π) he).trans (a.observed hv).2.symm)

theorem Axis.disjoint {u : Z → X} (a : Axis S P e π)
    (hc : ∀ x y, π (u x) = π (u y)) (hu : U ⊆ start S) :
    Disjoint (live e U) (live u U) := by
  refine disjoint_left.mpr fun w hw hv => ?_
  have he := (a.observed (live_mono e hu hw)).2
  obtain ⟨x,y,hxy⟩ := (mem_filter.mp hv).2
  apply hxy
  rw [he]
  simp only [Function.comp_apply,hc x y]

theorem Axis.lower (a : Axis S B.raw e π) (he : f ∘ e = B.out)
    (hu : U ⊆ start S) (hd : Determines U {f}) : B.width ≤ (live e U).card := by
  let V := (live e U).image (fun w => w ∘ e)
  have hv : V ⊆ start B.raw := by
    intro v h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact a.inputs (pull_wire e (hu (mem_filter.mp hw).1))
  apply (B.needed V hv ?_).trans ((card_le_card (filter_subset _ V)).trans card_image_le)
  intro x y hh r hr
  obtain rfl := mem_singleton.mp hr
  rw [← he]
  apply hd (x := e x) (y := e y) _ _ (mem_singleton_self _)
  intro w hw
  by_cases h : Varies (w ∘ e)
  · exact hh _ (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,h⟩,rfl⟩)
  exact not_ne_iff.mp fun hn => h ⟨x,y,hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
