import Mettapedia.Combinatorics.WitnessRigidity.PrivateGraph

/-!
# Bounding the face count by a smaller family of coordinate sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A L V K : Type*} [Fintype L] [Fintype A]
variable {H : Finset (Finset A)} {e : (A → L) → V} {F : K → Finset V}

def cylinder (b : A → L) (S : Finset A) := univ.filter (agrees S b)

theorem cylinder_bound (b : A → L) (S : Finset A) :
    (cylinder b S).card * Fintype.card L ^ S.card ≤ Fintype.card L ^ Fintype.card A := by
  have hc : (cylinder b S).card ≤ Fintype.card (↥(univ \ S : Finset A) → L) := by
    rw [← card_univ]
    apply card_le_card_of_injOn (forget L S) (fun _ _ => mem_univ _)
    intro x hx y hy he
    funext a
    by_cases ha : a ∈ S
    · exact ((mem_filter.mp hx).2 a ha).trans ((mem_filter.mp hy).2 a ha).symm
    · exact forget_eq.mp he a ha
  rw [Fintype.card_fun,Fintype.card_coe] at hc
  apply (Nat.mul_le_mul_right _ hc).trans_eq
  rw [← pow_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

theorem event_bound (b : A → L) {P : Finset (Finset A)} {t : ℕ}
    (h : ∀ S ∈ H, ∃ U ∈ P, U ⊆ S) (ht : ∀ U ∈ P, U.card = t) :
    (basis H b).card * Fintype.card L ^ t ≤ P.card * Fintype.card L ^ Fintype.card A := by
  have hs : basis H b ⊆ P.biUnion (cylinder b) := by
    intro x hx
    obtain ⟨S,hs,hh⟩ := basis_iff.mp hx
    obtain ⟨U,hu,h'⟩ := h S hs
    exact mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨mem_univ _,fun j hj => hh j (h' hj)⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [sum_mul]
  have hh (U) (hu : U ∈ P) : (cylinder b U).card * Fintype.card L ^ t ≤
      Fintype.card L ^ Fintype.card A := by
    rw [← ht U hu]
    exact cylinder_bound _ _
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hh

theorem event_threshold [Nonempty L] (b : A → L) {P : Finset (Finset A)} {t k : ℕ}
    (h : ∀ S ∈ H, ∃ U ∈ P, U ⊆ S) (ht : ∀ U ∈ P, U.card = t)
    (hk : k * P.card < Fintype.card L ^ t) :
    k * (basis H b).card < Fintype.card L ^ Fintype.card A := by
  have hp : 0 < Fintype.card L := Fintype.card_pos
  suffices hh : k * (basis H b).card * Fintype.card L ^ t <
      Fintype.card L ^ Fintype.card A * Fintype.card L ^ t from Nat.lt_of_mul_lt_mul_right hh
  calc
    _ = k * ((basis H b).card * Fintype.card L ^ t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left k (event_bound b h ht)
    _ = (k*P.card) * Fintype.card L ^ Fintype.card A := by ring
    _ < _ := (Nat.mul_lt_mul_of_pos_right hk (pow_pos hp _)).trans_eq (Nat.mul_comm _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
