import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessCount

/-!
# The upper bound for distinct rows and its equality case
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

open Profile
variable [Fintype W]

noncomputable def withZero (R : W → X → Prop) := insert (fun _ => False) (rows R)

theorem card_zero (R : W → X → Prop) :
    Fintype.card ↥(withZero R) = distinct R + 1 := by
  rw [Fintype.card_coe,withZero,card_insert_of_notMem]
  · rfl
  intro mem
  obtain ⟨w,⟨x,hx⟩,eq⟩ := mem_rows.mp mem
  rw [eq] at hx
  exact hx

noncomputable def project (R : W → X → Prop) (tag : X → I) (f : ↥(withZero R)) (i : I) :
    ↥(withZero (slice R tag i)) := by
  let g := fun x => tag x = i ∧ f.val x
  refine ⟨g,?_⟩
  apply mem_insert.mpr
  by_cases ok : ∃ x, g x
  · right
    have mem := mem_insert.mp f.property
    rcases mem with he|hf
    · obtain ⟨x,hx⟩ := ok
      simp [g,he] at hx
    obtain ⟨w,_,eq⟩ := mem_rows.mp hf
    have line : slice R tag i w = g := by
      funext x
      simp only [slice,g,eq]
    exact mem_rows.mpr ⟨w,line.symm ▸ ok,line⟩
  left
  exact funext (fun x => propext ⟨fun h => ok ⟨x,h⟩,False.elim⟩)

theorem project_inj (R : W → X → Prop) (tag : X → I) : Function.Injective (project R tag) := by
  intro f g h
  apply Subtype.ext
  funext x
  have eq := congrFun (congrArg Subtype.val (congrFun h (tag x))) x
  change (tag x = tag x ∧ f.val x) = (tag x = tag x ∧ g.val x) at eq
  simpa using eq

variable [Fintype I]

theorem count_upper (R : W → X → Prop) (tag : X → I) :
    distinct R + 1 ≤ ∏ i, (distinct (slice R tag i) + 1) := by
  have h := Fintype.card_le_of_injective _ (project_inj R tag)
  simpa only [Fintype.card_pi,card_zero] using h

theorem count_upper_iff (R : W → X → Prop) (tag : X → I) :
    distinct R + 1 = ∏ i, (distinct (slice R tag i) + 1) ↔
      Function.Surjective (project R tag) := by
  have h := Fintype.bijective_iff_injective_and_card (project R tag)
  rw [Function.Bijective,and_iff_right (project_inj R tag),
    and_iff_right (project_inj R tag)] at h
  simpa only [Fintype.card_pi,card_zero] using h.symm

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
