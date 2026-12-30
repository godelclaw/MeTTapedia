import Mettapedia.Combinatorics.WitnessRigidity.TriggerEmbeds

/-!
# The family of all realized directed intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

variable [Fintype I] {f : Pair I → Pair I}

def active (x : Pair I) := univ.filter fun i => x i = some true

def cross (x y : Pair I) := univ.filter (MeetAt x y)

def profile (X : Finset (Pair I)) (x : Pair I) :=
  (X.filter fun y => cross y x = ∅).image (cross x)

theorem mem_active : i ∈ active x ↔ x i = some true := by simp [active]

theorem mem_cross : i ∈ cross x y ↔ x i = some true ∧ y i = some false := by
  simp [cross,MeetAt]

theorem mem_profile : T ∈ profile X x ↔ ∃ y ∈ X, cross y x = ∅ ∧ cross x y = T := by
  simp only [profile,mem_image,mem_filter,and_assoc]

theorem profiles (X : Finset (Pair I)) (x : Pair I) : profile X x ⊆ (active x).powerset := by
  intro T ht
  obtain ⟨y,_,_,rfl⟩ := mem_profile.mp ht
  exact mem_powerset.mpr fun _ hj => mem_active.mpr (mem_cross.mp hj).1

theorem Embeds.exact (h : Embeds univ X f) (hx : x ∈ X) :
    (active (f x)).powerset ⊆ profile X x := by
  intro T ht
  obtain ⟨y,hy,hr⟩ := h.witness x hx T fun _ _ hj => mem_active.mp (mem_powerset.mp ht hj)
  apply mem_profile.mpr
  refine ⟨y,hy,?_,?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun i hi => (hr i (mem_univ _)).2 (mem_cross.mp hi)
  ext i
  exact mem_cross.trans (hr i (mem_univ _)).1

theorem Embeds.shrink (h : Embeds univ X f) (hx : x ∈ X) : active (f x) ⊆ active x := by
  intro i hi
  have he := mem_active.mp hi
  apply mem_active.mpr
  have hh := h.shift _ hx i (mem_univ _)
  unfold Shift at hh
  grind

/-- Each row gets a distinct image.
Its profile contains the full power set of its new active sites. -/
theorem compression (X : Finset (Pair I)) :
    ∃ f : Pair I → Pair I, Set.InjOn f X ∧
      ∀ x ∈ X, active (f x) ⊆ active x ∧ (active (f x)).powerset ⊆ profile X x := by
  obtain ⟨f,h⟩ := embed univ X
  exact ⟨f,h.inj,fun _ hx => ⟨h.shrink hx,h.exact hx⟩⟩

theorem full_profile (x : Pair I) : profile univ x = (active x).powerset := by
  apply Subset.antisymm (profiles _ _)
  intro T ht
  let y (i) := if i ∈ T then some false else none
  refine mem_profile.mpr ⟨y,mem_univ _,?_,?_⟩
  · ext i
    by_cases h : i ∈ T <;> simp [mem_cross,y,h]
  ext i
  by_cases h : i ∈ T
  · simp [mem_cross,y,h,mem_active.mp (mem_powerset.mp ht h)]
  simp [mem_cross,y,h]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
