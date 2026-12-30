import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyPlanes

/-!
# Extending a pair cover inside each group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}

variable (D : Data H n s m w) {g h : G} {j : J} {i a : Fin n} {x : Pt s}

variable [Fintype G] {U : Finset (Finset (Fin n))}


def liftRows (G : Type) [Fintype G] (U : Finset (Finset I)) :=
  ((univ : Finset G) ×ˢ U).image (fun p => ({p.1} : Finset G) ×ˢ p.2)

theorem lift_card (G : Type) [Fintype G] (U : Finset (Finset I)) :
    (liftRows G U).card ≤ Fintype.card G*U.card :=
  card_image_le.trans (by rw [card_product,card_univ])

theorem lift_cap (G : Type) [Fintype G] {U : Finset (Finset I)}
    (hw : ∀ A ∈ U, A.card ≤ u) : ∀ B ∈ liftRows G U, B.card ≤ u := by
  intro B hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  rw [card_product,card_singleton,one_mul]
  exact hw _ (mem_product.mp hp).2

theorem lift_mem {U : Finset (Finset I)} (g : G) {A : Finset I} (ha : A ∈ U) :
    ({g} : Finset G) ×ˢ A ∈ liftRows G U :=
  mem_image.mpr ⟨(g,A),mem_product.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem lift_tag (hc : CoverTwo U) (hn : 2 ≤ n) (he : g ≠ h) (i a : Fin n) :
    ∃ B ∈ liftRows G U, (g,i) ∈ B ∧ (h,a) ∉ B := by
  have hh : ({i} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hh
  obtain ⟨A,ha,hi,_⟩ := hc i j (fun h => hj (mem_singleton.mpr h.symm))
  exact ⟨_,lift_mem g ha,mem_product.mpr ⟨mem_singleton_self _,hi⟩,
    fun hb => he (mem_singleton.mp (mem_product.mp hb).1).symm⟩

theorem Data.pairs (hs : Good s b) (hc : CoverTwo U) :
    CoverTwo (D.planes ∪ liftRows G U) := by
  rintro ⟨g,i⟩ ⟨h,a⟩ hn
  by_cases he : g = h
  · subst h
    obtain ⟨A,ha,hi,hj⟩ := hc i a (fun h => hn (Prod.ext rfl h))
    exact ⟨_,mem_union_right _ (lift_mem g ha),mem_product.mpr ⟨mem_singleton_self _,hi⟩,
      mem_product.mpr ⟨mem_singleton_self _,hj⟩⟩
  obtain ⟨B,hb,hh⟩ := D.cross hs he i a
  exact ⟨_,mem_union_left _ hb,hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
