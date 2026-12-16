import Mettapedia.Combinatorics.WitnessRigidity.Paths

/-!
# Splitting removes repeated columns

A private auxiliary bit for each path distinguishes it from every
other path. Within a path the two coordinates differ on exactly the
messages detected by its test.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]
variable {d : J → Finset I → B} {t : H → Finset I → B}

structure Distinct {X J : Type*} (p : X → J → B) : Prop where
  zero : ∃ x, ∀ j, p x j = 0
  varies : ∀ j, ∃ x, p x j ≠ 0
  separates : ∀ i j, (∀ x, p x i = p x j) → i = j

omit [Fintype I] [Fintype J] [Fintype H] [DecidableEq J] in
theorem distinct (hd : Distinct (base d)) (h₀ : ∀ j, d j ∅ = 0)
    (ht : ∀ h, t h ∅ = 0) (hn : ∀ h, ∃ x, t h x ≠ 0) : Distinct (row d t) := by
  let z (x : Finset I) (y : Finset H) := x.disjSum y
  have a (i) (x : Finset I) (y) : row d t (z x y) (.inl i) = base d x i := by
    simp [row,z]
  have b (h b) (y : Finset H) : row d t (z ∅ y) (.inr (h,b)) = bit B h y := by
    cases b <;> simp only [row,z,toLeft_disjSum,toRight_disjSum,ht,add_zero]
  have c (i) : base d ∅ i = 0 := by cases i <;> simp [base,h₀,bit]
  have cross (i) (h : H) (u : Bool) :
      row d t (z ∅ {h}) (.inl i) ≠ row d t (z ∅ {h}) (.inr (h,u)) := by
    rw [a,b,c,bit,ite_eq_left (mem_singleton_self _)]
    exact zero_ne_one
  constructor
  · refine ⟨z ∅ ∅,?_⟩
    rintro (i|⟨h,u⟩)
    · rw [a,c]
    · rw [b]; simp [bit]
  · rintro (i|⟨h,u⟩)
    · obtain ⟨x,hx⟩ := hd.varies i
      exact ⟨z x ∅,by rwa [a]⟩
    · exact ⟨z ∅ {h},by rw [b]; simp [bit]⟩
  · rintro (i|⟨h,u⟩) (j|⟨k,v⟩) he
    · exact congrArg Sum.inl (hd.separates _ _ (fun x => by
        simpa only [a] using he (z x ∅)))
    · exact (cross i k v (he _)).elim
    · exact (cross j h u (he _).symm).elim
    · have eq : h = k := by
        by_contra ne
        have := he (z ∅ {h})
        rw [b,b] at this
        simp [bit,Ne.symm ne] at this
      subst k
      obtain ⟨x,hx⟩ := hn h
      specialize he (z x ∅)
      cases u <;> cases v <;>
        first | rfl | (simp only [row,z,toLeft_disjSum,toRight_disjSum] at he; simp [hx] at he)

theorem distinct_codewords (hd : Distinct (base d)) (h₀ : ∀ j, d j ∅ = 0)
    (ht : ∀ h, t h ∅ = 0) (hn : ∀ h, ∃ x, t h x ≠ 0) :
    ∅ ∈ codewords (expand d t) ∧ (∀ j, ∃ x ∈ codewords (expand d t), j ∈ x) ∧
    ∀ i j, i ≠ j → ∃ x ∈ codewords (expand d t), (i ∈ x ↔ j ∈ x) → False := by
  have hr := distinct hd h₀ ht hn
  refine ⟨mem_image.mpr ⟨∅,mem_univ _,anchor h₀ ht⟩,fun j => ?_,fun i j ne => ?_⟩
  · obtain ⟨x,hx⟩ := hr.varies j
    refine ⟨_,mem_image_of_mem _ (mem_univ x),?_⟩
    exact (mem_filter.mpr ⟨mem_univ _,(dichotomy _).resolve_left hx⟩)
  · by_contra! h
    apply ne
    apply hr.separates
    intro x
    have he := h _ (mem_image_of_mem _ (mem_univ x))
    rw [← read,← read]
    simp only [bit,he]

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
