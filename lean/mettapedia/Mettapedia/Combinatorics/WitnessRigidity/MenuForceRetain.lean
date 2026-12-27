import Mettapedia.Combinatorics.WitnessRigidity.MenuForceExpose

/-!
# Keeping two thirds of any weighted menu per seed site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

variable {V : Type*} {L D : Finset (V → Colour)} {s t : Finset V} {x y : V → Colour}

def skip (L : Finset (V → Colour)) (v : V) (c : Colour) :=
  L.filter fun y => y v ≠ c

theorem share (L : Finset (V → Colour)) (w : (V → Colour) → ℕ) (v : V) :
    ∃ c : Colour, 2 * ∑ y ∈ L, w y ≤ 3 * ∑ y ∈ skip L v c, w y := by
  have eq : ∑ c, ∑ y ∈ skip L v c, w y = 2 * ∑ y ∈ L, w y := by
    simp only [skip,sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have h : (univ.filter fun c : Colour => y v ≠ c) = univ.erase (y v) := by
      ext c
      simp [ne_comm]
    rw [← sum_filter,h,sum_const,card_erase_of_mem (mem_univ _)]
    simp [Colour]
  obtain ⟨c,_,hb⟩ := exists_max_image (univ : Finset Colour)
    (fun c => ∑ y ∈ skip L v c, w y) univ_nonempty
  refine ⟨c,?_⟩
  rw [← eq]
  apply (sum_le_sum hb).trans_eq
  simp [Colour]

theorem retain (L : Finset (V → Colour)) (w : (V → Colour) → ℕ) (s : Finset V) :
    ∃ D ⊆ L, (∃ x, ∀ y ∈ D, Avoid y x s) ∧
      2^s.card * ∑ y ∈ L, w y ≤ 3^s.card * ∑ y ∈ D, w y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L,Subset.rfl,⟨fun _ => 0,by simp [Avoid]⟩,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨D,sub,⟨x,avoid⟩,le⟩ := ih
    obtain ⟨c,hc⟩ := share D w v
    refine ⟨skip D v c,(filter_subset _ D).trans sub,⟨Function.update x v c,?_⟩,?_⟩
    · intro y hy i hi
      obtain ⟨h,ne⟩ := mem_filter.mp hy
      rcases mem_insert.mp hi with rfl | hi
      · rwa [Function.update_self]
      rw [Function.update_of_ne (by rintro rfl; contradiction : i ≠ v)]
      exact avoid y h i hi
    rw [card_insert_of_notMem hv,pow_succ,pow_succ]
    calc
      _ = 2 * (2^s.card * ∑ y ∈ L, w y) := by ring
      _ ≤ 2 * (3^s.card * ∑ y ∈ D, w y) := Nat.mul_le_mul_left _ le
      _ = 3^s.card * (2 * ∑ y ∈ D, w y) := by ring
      _ ≤ 3^s.card * (3 * ∑ y ∈ skip D v c, w y) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

theorem seed_of_avoid (h : ∀ y ∈ D, Avoid y x s) : Seed D s := by
  intro y hy
  choose b ok using fun i : ↥s => force_letter (y i) (x i) (h y hy _ i.property)
  let w := fun i => if hi : i ∈ s then b ⟨i,hi⟩ else 0
  have eq (i) (hi : i ∈ s) : w i = b ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨w,fun i hi => by rw [eq i hi]; exact (ok ⟨i,hi⟩).1,?_⟩
  intro z hz avoid i hi
  exact (ok ⟨i,hi⟩).2 _ (h z hz i hi) (by rw [← eq]; exact avoid i hi)

variable [Fintype V]

theorem Expose.weighted (h : Expose L s) (w : (V → Colour) → ℕ) :
    ∃ D ⊆ L, Seed D univ ∧ 2^s.card * ∑ y ∈ L, w y ≤ 3^s.card * ∑ y ∈ D, w y := by
  obtain ⟨D,sub,⟨_,avoid⟩,le⟩ := retain L w s
  exact ⟨D,sub,(h.restrict sub).finish (seed_of_avoid avoid),le⟩

theorem Expose.width {X Y : Type*} [Fintype X] {R : X → Y → Prop}
    (h : Expose L s) (input : (V → Colour) → X) (output : (V → Colour) → Y)
    (ok : ∀ x, ∀ y ∈ L, R (input x) (output y) ↔ Avoid y x univ) :
    2^s.card * L.card ≤ 3^s.card * freeWidth R univ := by
  obtain ⟨D,sub,test,le⟩ := h.weighted fun _ => 1
  simp at le
  exact le.trans (Nat.mul_le_mul_left _ (test.width input output fun x y hy => ok x y (sub hy)))

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
