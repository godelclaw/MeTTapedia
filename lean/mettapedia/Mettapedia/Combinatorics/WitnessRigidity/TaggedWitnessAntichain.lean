import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessCombine

/-!
# Loss under optimized pricing is bounded by the width of the price order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

variable {P : Type*} [Preorder P] {a : ℕ}

def Apart {J : Type*} (q : J → P) := ∀ i j, q i ≤ q j → i = j

def AntichainBound (P : Type*) [Preorder P] (a : ℕ) :=
  ∀ n : ℕ, ∀ q : Fin n → P, Apart q → n ≤ a

theorem AntichainBound.card (bound : AntichainBound P a)
    {J : Type*} (s : Finset J) (q : J → P)
    (h : ∀ i ∈ s, ∀ j ∈ s, q i ≤ q j → i = j) : s.card ≤ a := by
  let e := (Fintype.equivFinOfCardEq (α := ↥s) (Fintype.card_coe s)).symm
  apply bound _ (fun j => q (e j))
  intro i j le
  exact e.injective (Subtype.ext (h _ (e i).2 _ (e j).2 le))

theorem total (all : ∀ p q : P, p ≤ q ∨ q ≤ p) : AntichainBound P 1 := by
  intro n q h
  by_contra! lt
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,lt⟩
  have ne : i ≠ j := by simp [i,j]
  rcases all (q i) (q j) with le | le
  · exact ne (h i j le)
  exact ne (h j i le).symm

variable [Fintype I] [Nonempty P]

theorem Pins.factor (h : Pins R t tag pin) (bound : AntichainBound P a)
    {d : I → Finset W} {p : I → W → P} (sub : ∀ i, d i ⊆ t)
    (test : ∀ i, Private (slice R tag i) (fixed (p i)) (d i)) :
    ∑ i, (d i).card ≤ best P R t * a := by
  let s := univ.sigma d
  let f := pinned pin
  refine le_trans ?_ (Nat.mul_le_mul_right a (h.image_le sub test))
  change _ ≤ (s.image f).card * a
  rw [← card_sigma]
  by_contra! lt
  obtain ⟨v,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun z hz => mem_image_of_mem f hz) lt
  refine many.not_ge (bound.card _ (fun z => p z.1 z.2) ?_)
  rintro ⟨i,w⟩ hw ⟨j,u⟩ hu le
  obtain ⟨hw,eqw⟩ := mem_filter.mp hw
  obtain ⟨hu,equ⟩ := mem_filter.mp hu
  obtain ⟨rfl,rfl⟩ := h.collision sub test (mem_sigma.mp hu).2 (mem_sigma.mp hw).2
    (equ.trans eqw.symm) le
  rfl

theorem Pins.optimized (h : Pins R t tag pin) (bound : AntichainBound P a) :
    ∑ i, best P (slice R tag i) t ≤ best P R t * a := by
  choose q hq using fun i => achieved P (slice R tag i) t
  choose e sub test size using fun i => width_attained (slice R tag i) (fixed (q i)) t
  simpa only [size,hq] using h.factor bound sub test

theorem Pins.best_eq (h : Pins R t tag pin) (A : Type*) [LinearOrder A] [Nonempty A] :
    best A R t = ∑ i, best A (slice R tag i) t := by
  refine le_antisymm (best_upper A _ _ _) ?_
  simpa only [mul_one] using h.optimized (total (le_total (α := A)))

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
