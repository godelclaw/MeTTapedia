import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceCube

/-!
# The exact local obstruction to reusing a tree that finds a safe position
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}

theorem line {x y : I → Bool} {i : I} (h : ∀ a, a ≠ i → x a = y a) :
    y = x ∨ y = flip i x := by
  by_cases hi : x i = y i
  · exact Or.inl (funext fun a => (if ha : a = i then ha.symm ▸ hi else h _ ha).symm)
  right
  funext a
  by_cases ha : a = i
  · subst a
    cases hx : x i <;> cases hy : y i <;> simp_all
  rw [flip_away ha,h a ha]

variable [Fintype I] [DecidableEq I]

theorem square_iff : Square f ↔ Transfers (Safe f) (Value f) := by
  constructor
  · rintro hs x s ⟨i,hi⟩
    refine ⟨f x,fun z hz => (connected x s ?_ z hz).symm⟩
    intro y hy j hj
    exact hs y i j (hi _ hy) (hi _ (fun a ha => (hy a ha).trans
      (flip_away (show a ≠ j from fun he => hj (he ▸ ha)) y).symm))
  intro ht x i j hi hj
  let s := univ.erase j
  have hh : Ready (Safe f) x s := by
    refine ⟨i,fun y hy => ?_⟩
    rcases line (i := j) (x := x) (y := y) (fun a ha =>
      hy a (mem_erase.mpr ⟨ha,mem_univ _⟩)) with rfl|rfl
    · exact hi
    exact hj
  obtain ⟨b,hb⟩ := ht x s hh
  exact (hb x (by simp)).trans (hb (flip j x) (fun a ha =>
    (flip_away (mem_erase.mp ha).1 x).symm)).symm

theorem reverse (h : ∀ x, ∃ i, Safe f x i) : Transfers (Value f) (Safe f) := by
  rintro x s ⟨b,hb⟩
  by_cases hs : s = univ
  · obtain ⟨i,hi⟩ := h x
    refine ⟨i,fun y hy => ?_⟩
    have he : x = y := funext fun a => hy a (by simp [hs])
    rwa [← he]
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by by_contra! h; exact hs (eq_univ_of_forall h)
  refine ⟨i,fun y hy => (hb y hy).trans (hb (flip i y) ?_).symm⟩
  exact fun a ha => (hy a ha).trans
    (flip_away (show a ≠ i from fun he => hi (he ▸ ha)) y).symm

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
