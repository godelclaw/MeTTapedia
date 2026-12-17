import Mettapedia.Combinatorics.WitnessRigidity.InteriorIncidence

/-!
# When every dimension is seen on a positive label

Each of the four sampled points has exactly two positive pivot
bits. Each positive restriction saturates its dimension bound.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


variable {D : Finset (Finset ι)}

structure Saturated (V : Submodule F (Finset ι → F)) (Y : Finset ι)
    (D : Finset (Finset ι)) : Prop extends HighSample V Y D where
  four : Y.card = 4
  count : D.card = 4
  pair : ∀ x ∈ D, (x ∩ Y).card = 2
  cap : ∀ i ∈ Y, countAt V i ≤ (atBit D i).card

theorem saturation (a : HighSample V Y D) (big : 4 ≤ Y.card)
    (cnt : D.card = 4) (cap : ∀ i ∈ Y, countAt V i ≤ 2) : Saturated V Y D := by
  have t := incidence_le a cap
  rw [cnt] at t
  have e : Y.card = 4 := by omega
  have l (i) (hi : i ∈ Y) : (atBit D i).card ≤ 2 := (a.localize i).1.trans (cap i hi)
  have u (x) (hx : x ∈ D) : 2 ≤ (x ∩ Y).card := by
    have := (mem_filter.mp (a.high hx)).2
    omega
  have bound : ∑ i ∈ Y, (atBit D i).card ≤ ∑ _ ∈ Y, 2 := sum_le_sum l
  have other : ∑ _ ∈ D, 2 ≤ ∑ x ∈ D, (x ∩ Y).card := sum_le_sum u
  rw [sum_labels] at bound
  simp only [sum_const,smul_eq_mul,e,cnt] at bound other
  refine ⟨a,e,cnt,?_,?_⟩
  · intro x hx
    by_contra v
    have b : ∑ _ ∈ D, 2 < ∑ x ∈ D, (x ∩ Y).card :=
      sum_lt_sum u ⟨x,hx,lt_of_le_of_ne (u _ hx) (Ne.symm v)⟩
    simp only [sum_const,smul_eq_mul,cnt] at b
    omega
  intro i hi
  by_contra! no
  have b : ∑ i ∈ Y, (atBit D i).card < ∑ _ ∈ Y, 2 :=
    sum_lt_sum l ⟨i,hi,no.trans_le (cap i hi)⟩
  rw [sum_labels] at b
  simp only [sum_const,smul_eq_mul,e] at b
  omega

theorem Saturated.off (a : Saturated V Y D) (hu : u ∈ V)
    (hi : i ∈ Y) (ix : i ∈ x) (z : ∀ d ∈ D, i ∈ d → u d = 0) : u x = 0 := by
  have e := (a.localize i).2 (a.cap i hi) u hu
    (fun d hd => z _ (mem_filter.mp hd).1 (mem_filter.mp hd).2)
  simpa [cut_apply,onSide,ix] using congrFun e x

theorem Saturated.only (a : Saturated V Y D) (hu : u ∈ V)
    (z : ∀ d ∈ D, u d ≠ 0 → d ∩ Y ⊆ T) (x) (nz : u x ≠ 0) : x ∩ Y ⊆ T := by
  intro i hi
  by_contra no
  apply nz
  apply a.off hu (mem_inter.mp hi).2 (mem_inter.mp hi).1
  intro d hd id
  by_contra ne
  exact no (z d hd ne (mem_inter.mpr ⟨id,(mem_inter.mp hi).2⟩))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
