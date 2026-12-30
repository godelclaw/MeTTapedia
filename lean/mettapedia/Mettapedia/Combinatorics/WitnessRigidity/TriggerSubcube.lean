import Mettapedia.Combinatorics.WitnessRigidity.TriggerSeeds

/-!
# Columns supported on the sites allowed by a hereditary test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

theorem flip_set (T S : Finset I) : (cube S).image (Rigidity.flip T) = cube S := by
  have hh (x : Pair I) (hx : x ∈ cube S) : Rigidity.flip T x ∈ cube S := by
    refine mem_cube.mpr fun j hj => ?_
    simp [Rigidity.flip,mem_cube.mp hx j hj]
  exact Subset.antisymm (image_subset_iff.mpr hh)
    (fun x hx => mem_image.mpr ⟨_,hh x hx,flip_involutive _ _⟩)

theorem flip_active (hx : x ∈ cube S) :
    active (Rigidity.flip (S \ R) x) = (active x ∩ R) ∪ (passive x \ R) := by
  ext i
  by_cases hs : i ∈ S
  · by_cases hr : i ∈ R
    · simp [mem_active,Rigidity.flip,hr]
    cases he : x i with
    | none => simp [mem_active,mem_passive,Rigidity.flip,he,hr]
    | some b => cases b <;> simp [mem_active,mem_passive,Rigidity.flip,he,hr,hs]
  simp [mem_active,mem_passive,Rigidity.flip,mem_cube.mp hx _ hs]

theorem Supports.good_iff (h : Supports S H R) (hh : Antitone H) (hx : x ∈ cube S) :
    Good R.powerset H x ↔ H (active (Rigidity.flip (S \ R) x)) := by
  rw [Good,mem_powerset,hit_power,flip_active hx]
  constructor
  · rintro ⟨hp,he⟩
    rwa [sdiff_eq_empty_iff_subset.mpr hp,union_empty]
  intro hu
  refine ⟨?_,hh subset_union_left hu⟩
  intro i hi
  by_contra hn
  exact hn (h.2 i (passive_in hx hi)
    (hh (singleton_subset_iff.mpr (mem_union_right _ (mem_sdiff.mpr ⟨hi,hn⟩))) hu))

theorem Supports.equality (h : Supports S H R) (hh : Antitone H) :
    total S R.powerset H = best S H := by
  rw [total,best,as_sum,as_sum]
  have he := sum_image (f := fun x => mark (H (active x))) (s := cube S)
    (flip_involutive (S \ R)).injective.injOn
  rw [flip_set] at he
  rw [he]
  refine sum_congr rfl fun x hx => ?_
  rw [h.good_iff hh hx]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
