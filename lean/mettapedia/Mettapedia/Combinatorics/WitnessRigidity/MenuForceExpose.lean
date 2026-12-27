import Mettapedia.Combinatorics.WitnessRigidity.ProfileGraph

/-!
# Isolating a word by excluding one letter per coordinate

After the seed is read, the next coordinate may depend on the target
word and the already exposed sites. A forbidden letter common to the
remaining competitors leaves at most two choices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

variable {V : Type*} {L D : Finset (V → Colour)} {s t : Finset V} {x y : V → Colour}

def Avoid (y x : V → Colour) (s : Finset V) := ∀ i ∈ s, y i ≠ x i

def Same (z y : V → Colour) (s : Finset V) := ∀ i ∈ s, z i = y i

def Isolate (D : Finset (V → Colour)) (s : Finset V) (y x : V → Colour) :=
  Avoid y x s ∧ ∀ z ∈ D, Avoid z x s → Same z y s

def Seed (D : Finset (V → Colour)) (s : Finset V) :=
  ∀ y ∈ D, ∃ x, Isolate D s y x

variable [Fintype V]

def Expose (L : Finset (V → Colour)) (s : Finset V) :=
  ∀ y ∈ L, ∀ t, s ⊆ t → t ≠ univ → ∃ v ∉ t, ∃ c, ∀ z ∈ L, Same z y t → z v ≠ c

theorem Expose.restrict (h : Expose L s) (sub : D ⊆ L) : Expose D s := by
  intro y hy t st small
  obtain ⟨v,hv,c,ok⟩ := h y (sub hy) t st small
  exact ⟨v,hv,c,fun z hz => ok z (sub hz)⟩

theorem force_letter (a c : Colour) (ne : a ≠ c) :
    ∃ b, a ≠ b ∧ ∀ d : Colour, d ≠ c → d ≠ b → d = a := by decide +revert

theorem Expose.step (h : Expose L s) (hy : y ∈ L) (st : s ⊆ t)
    (small : t ≠ univ) (test : Isolate L t y x) :
    ∃ u, t ⊂ u ∧ ∃ w, Isolate L u y w := by
  obtain ⟨v,hv,c,ok⟩ := h y hy t st small
  obtain ⟨b,good,only⟩ := force_letter (y v) c (ok y hy fun _ _ => rfl)
  let w := Function.update x v b
  have here : w v = b := Function.update_self _ _ _
  have rest (i) (hi : i ∈ t) : w i = x i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨insert v t,ssubset_insert hv,w,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [here]
    rw [rest i hi]
    exact test.1 _ hi
  intro z hz avoid
  have same := test.2 z hz fun i hi => by
    rw [← rest i hi]
    exact avoid i (mem_insert_of_mem hi)
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact only _ (ok z hz same) (by rw [← here]; exact avoid _ (mem_insert_self _ _))
  exact same i hi

theorem Expose.close {t : Finset V} {x : V → Colour} (h : Expose L s) (hy : y ∈ L) (st : s ⊆ t)
    (test : Isolate L t y x) : ∃ w, Isolate L univ y w := by
  by_cases e : t = univ
  · exact ⟨x,e ▸ test⟩
  obtain ⟨u,more,w,good⟩ := h.step hy st e test
  exact h.close hy (st.trans more.1) good
termination_by Fintype.card V - t.card
decreasing_by
  have := card_lt_card more
  have := card_le_univ u
  omega

theorem Expose.finish (h : Expose L s) (b : Seed L s) : Seed L univ := by
  intro y hy
  obtain ⟨x,test⟩ := b y hy
  exact h.close hy Subset.rfl test

theorem Seed.width {X Y : Type*} [Fintype X] {R : X → Y → Prop}
    (b : Seed L univ) (input : (V → Colour) → X) (output : (V → Colour) → Y)
    (ok : ∀ x, ∀ y ∈ L, R (input x) (output y) ↔ Avoid y x univ) :
    L.card ≤ freeWidth R univ := by
  choose x test using fun y : ↥L => b y.val y.property
  have diag (i : ↥L) : R (input (x i)) (output i.val) :=
    (ok _ _ i.property).mpr (test i).1
  have single (i j : ↥L) (h : R (input (x i)) (output j.val)) : i = j := by
    apply Subtype.ext
    funext v
    exact ((test i).2 _ j.property ((ok _ _ j.property).mp h) v (mem_univ _)).symm
  have inj : Function.Injective (fun i : ↥L => input (x i)) := by
    intro i j e
    apply single i j
    rw [show input (x i) = input (x j) from e]
    exact diag j
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  exact free_iff.mpr ⟨fun i => input (x (e i)),fun i => output (e i).val,
    inj.comp e.injective,fun _ => mem_univ _,fun _ => diag _,fun i j _ h =>
    e.injective (single _ _ h)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
