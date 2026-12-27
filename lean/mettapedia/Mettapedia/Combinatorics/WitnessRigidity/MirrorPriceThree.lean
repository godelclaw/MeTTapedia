import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceBlocks

/-!
# Reflection geometry of an antipodal three-face

At distance three the three reflections take one cell to the other
three odd-to-even antipodes. The product of two distinct reflections
is the third one on those cells.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

namespace Cube

variable [Fintype I] (C : Cube I X)

def directions (z : X × X) := univ.filter fun i => C.bit i z.1 ≠ C.bit i z.2

theorem mem (i : I) (z : X × X) : i ∈ C.directions z ↔ C.bit i z.1 ≠ C.bit i z.2 :=
  by simp [directions]

omit [Fintype I] in
theorem opposite (i : I) (x : X) : C.bit i (C.turn i x) = !C.bit i x := by
  have h := C.diff i x
  cases h₁ : C.bit i (C.turn i x) <;> cases h₂ : C.bit i x <;> simp_all

theorem unchanged (i : I) (z : X × X) :
    C.directions (reflect C i z) = C.directions z := by
  ext j
  rw [mem,mem]
  by_cases e : j = i
  · subst j
    simp [reflect,opposite,ne_comm]
  · obtain ⟨l,r⟩ := exchange C j i (Ne.symm e) z
    rw [l,r,ne_comm]

theorem third {z : X × X} (n : (C.directions z).card = 3)
    {i j : I} (_a : i ∈ C.directions z) (_b : j ∈ C.directions z) (ne : i ≠ j) :
    ∃ k ∈ C.directions z, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have e : C.directions z ⊆ {i,j} := by
    intro k hk
    by_cases ki : k = i
    · simp [ki]
    · simp [h k hk ki]
  have v := card_le_card e
  simp [n,ne] at v

/-- The bit observations need only distinguish vertices. -/
def Faithful := ∀ x y, (∀ i, C.bit i x = C.bit i y) → x = y

theorem compose (inj : C.Faithful) {z : X × X} (n : (C.directions z).card = 3)
    {i j k : I} (a : i ∈ C.directions z) (b : j ∈ C.directions z) (c : k ∈ C.directions z)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    reflect C i (reflect C j z) = reflect C k z := by
  have span : ({i,j,k} : Finset I) = C.directions z :=
    eq_of_subset_of_card_le (by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> assumption)
      (by simp [n,ij,ki.symm,kj.symm])
  have e (x y : X) (p : ∀ r, r ∈ C.directions z ↔ C.bit r x ≠ C.bit r y) :
      C.turn i (C.turn j x) = C.turn k y := by
    apply inj
    intro r
    by_cases u : r = i
    · subst r
      rw [opposite,C.same _ _ _ ij,C.same _ _ _ ki.symm]
      have h := (p _).mp a
      cases h₁ : C.bit i x <;> cases h₂ : C.bit i y <;> simp_all
    by_cases v : r = j
    · subst r
      rw [C.same _ _ _ u,opposite,C.same _ _ _ kj.symm]
      have h := (p _).mp b
      cases h₁ : C.bit j x <;> cases h₂ : C.bit j y <;> simp_all
    rw [C.same _ _ _ u,C.same _ _ _ v]
    by_cases w : r = k
    · subst r
      rw [opposite]
      have h := (p _).mp c
      cases h₁ : C.bit k x <;> cases h₂ : C.bit k y <;> simp_all
    rw [C.same _ _ _ w]
    by_contra h
    have := (p _).mpr h
    rw [← span] at this
    simp [u,v,w] at this
  exact Prod.ext (e _ _ (fun r => C.mem r z)) (e _ _ (fun r => (C.mem r z).trans ne_comm))

end Cube

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
