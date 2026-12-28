import Mettapedia.Combinatorics.WitnessRigidity.PrivateTwelve

/-!
# Twelve columns suffice on six bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section


def digits (n : ℕ) : Bits (Fin 6) := fun i => n.testBit i.val

def groups : Fin 12 → Finset ℕ :=
  ![{1,2,4,8,16,32},
    {0,3,5,9,17,33},
    {28,44,52,56,61,62},
    {29,45,53,57,60,63},
    {19,35,49,50,55,59},
    {18,34,48,51,54,58},
    {7,11,13,14,31,47},
    {6,10,12,15,30,46},
    {20,23,25,37},
    {21,22,24,36},
    {26,38,40,43},
    {27,39,41,42}]

def book (i : Fin 12) := (groups i).image digits

set_option maxHeartbeats 1600000 in
theorem book_all : (univ.biUnion book).card = 64 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem book_test : ∀ i, ∀ n ∈ groups i, ∃ j : Fin 6, ∀ m ∈ groups i,
    digits m j = digits n j → m = n := by decide +kernel

theorem book_private (i : Fin 12) : IsolatedBits (book i) := by
  intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj⟩ := book_test i n hn
  refine ⟨j,fun y hy he => ?_⟩
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
  exact congrArg digits (hj m hm he)

theorem twelve_cover : PrivateCover (oneBit (Fin 6)) book := by
  refine ⟨fun y => ?_,fun i => private_bits.mpr (book_private i)⟩
  have he : univ.biUnion book = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [book_all]; simp [Bits])
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show y ∈ univ.biUnion book by rw [he];simp)
  exact ⟨i,hi⟩

theorem width_six : freeWidth (face (L := Bool) (oneBit (Fin 6))) univ = 6 := by
  apply le_antisymm
  · exact width_le_iff.mpr fun _ _ h => (single_bound (by simp) (private_bits.mp h)).trans
      (by simp)
  have hc : (book 0).card = 6 := by decide +kernel
  exact hc.symm.trans_le (card_le_width (subset_univ _) (twelve_cover.2 0))

theorem exact_twelve {V : Type*} (e : Bits (Fin 6) → V) (he : Function.Injective e) :
    (∃ F : Fin 12 → Finset V, Exhausts (oneBit (Fin 6)) e F) ∧
    ∀ (C : Type) [Fintype C] (F : C → Finset V), Exhausts (oneBit (Fin 6)) e F →
      12 ≤ Fintype.card C :=
  ⟨(exhausts_iff he).mpr ⟨book,twelve_cover⟩,fun _ _ _ => twelve (by simp)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
