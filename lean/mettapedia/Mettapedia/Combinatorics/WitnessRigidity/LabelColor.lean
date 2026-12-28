import Mettapedia.Combinatorics.WitnessRigidity.LabelLogarithm

/-!
# Obstructing filters as color classes with no complete star
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B K Y L : Type*}

/-- A center in the same color as a representative for every label.
A second occurrence of the center's deletion does not count as a leaf. -/
def Star (d : B → Y) (g : B → Y → L) (c : B → K) (i : B) :=
  ∀ a, ∃ j, c j = c i ∧ d j ≠ d i ∧ g i (d j) = a

variable [Fintype B] {d : B → Y} {g : B → Y → L}

theorem universal_iff :
    Universal K d g ↔ ∀ c : B → K, ∃ i, Star d g c i := by
  constructor
  · intro h c
    let F (k : K) := (univ.filter (fun j => c j = k)).image d
    obtain ⟨i,hi⟩ := h F
    refine ⟨i,fun a => ?_⟩
    obtain ⟨y,hy,hne,he⟩ := hi (c i)
      (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩) a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨j,(mem_filter.mp hj).2,hne,he⟩
  · intro h F
    by_contra! hbad
    have hh (i : B) : ∃ k, Fails d g i (F k) := by
      by_contra! hn
      apply hbad i
      intro k hi a
      by_contra he
      exact hn k ⟨hi,a,fun y hy hne hya => he ⟨y,hy,hne,hya⟩⟩
    choose c hc using hh
    obtain ⟨i,hi⟩ := h c
    obtain ⟨_,a,ha⟩ := hc i
    obtain ⟨j,hj,hne,he⟩ := hi a
    exact ha (d j) (by rw [← hj]; exact (hc j).1) hne he

/-- Injective renaming of witnesses preserves and reflects universality.
The values on all points outside the chosen support can be arbitrary. -/
theorem rename_iff {Z : Type*} (e : Y ↪ Z) (f : B → Z → L)
    (hf : ∀ i j, f i (e (d j)) = g i (d j)) :
    Universal K (e ∘ d) f ↔ Universal K d g := by
  rw [universal_iff,universal_iff]
  simp only [Star,Function.comp_apply,ne_eq,e.injective.eq_iff,hf]

/-- Colliding deletion points can always be separated on a fresh domain
when the maps are unrestricted. Thus a lower bound for identity deletions
already holds on arbitrary witness domains. -/
theorem lift_identity (h : Universal K d g) :
    Universal K (id : B → B) (fun i j => g i (d j)) := by
  rw [universal_iff] at h ⊢
  intro c
  obtain ⟨i,hi⟩ := h c
  refine ⟨i,fun a => ?_⟩
  obtain ⟨j,hj,hne,he⟩ := hi a
  exact ⟨j,hj,fun h => hne (congrArg d h),he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
