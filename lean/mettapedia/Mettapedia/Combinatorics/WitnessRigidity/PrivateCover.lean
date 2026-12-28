import Mettapedia.Combinatorics.WitnessRigidity.PrivateWidth

/-!
# The least full-menu cover and a layer of unpriced private points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section

variable {A L : Type*} [Fintype L] [Fintype A]
variable {H : Finset (Finset A)} {U : Finset (A → L)} {b : A → L} {k : ℕ}

def price (b y : A → L) := (support b y).card

theorem covers_iff :
    Covers (face H) (fixed (price b)) univ U ↔ basis H b ⊆ U := by
  constructor
  · intro h d hd
    obtain ⟨S,hs,ha⟩ := basis_iff.mp hd
    obtain ⟨z,hz,hz',hc⟩ := h d (mem_univ _) (S,d) ⟨hs,fun _ _ => rfl⟩
    exact maximal_support ha hz'.2 hc ▸ hz
  · rintro h d _ ⟨S,w⟩ ⟨hs,ha⟩
    let z := fun i => if i ∈ S then b i else d i
    have hz : agrees S b z := fun i hi => ite_eq_left hi
    refine ⟨z,h (basis_iff.mpr ⟨S,hs,hz⟩),⟨hs,?_⟩,?_⟩
    · intro i hi
      have hh := (mem_sdiff.mp hi).2
      exact (ite_eq_right hh).trans (ha i hi)
    · apply card_le_card
      intro i hi
      by_cases hh : i ∈ S
      · exact False.elim (mem_support.mp hi (hz i hh))
      · simpa [z,hh] using hi

theorem small_iff :
    Small (face H) (fixed (price b)) univ k ↔ (basis H b).card ≤ k := by
  constructor
  · exact fun ⟨_,_,hl,h⟩ => (card_le_card (covers_iff.mp h)).trans hl
  · exact fun h => ⟨_,subset_univ _,h,covers_iff.mpr (Subset.refl _)⟩

def layer (b : A → L) (k : ℕ) := univ.filter (fun y => price b y = k)

theorem private_layer {y : A → L} (hy : y ∈ basis H b) :
    ∃ S ∈ H, y ∈ layer b (price b y) ∧
      ∀ z ∈ layer b (price b y), forget L S z = forget L S y → z = y := by
  obtain ⟨S,hs,ha⟩ := basis_iff.mp hy
  refine ⟨S,hs,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun z hz he =>
    maximal_support ha ?_ (mem_filter.mp hz).2.le⟩
  exact fun i hi => forget_eq.mp he i (mem_sdiff.mp hi).2

theorem layer_private (H : Finset (Finset A)) (b : A → L) (k : ℕ) :
    Private (face H) (fun _ _ => (0 : ℕ)) (basis H b ∩ layer b k) := by
  intro y hy
  obtain ⟨hu,hv⟩ := mem_inter.mp hy
  obtain ⟨c,hc,he⟩ := basis_private H b y hu
  refine ⟨c,hc,fun z hz h _ => he z (mem_inter.mp hz).1 h ?_⟩
  exact ((mem_filter.mp (mem_inter.mp hz).2).2.trans (mem_filter.mp hv).2.symm).le

theorem feasible_size (H : Finset (Finset A)) (b : A → L) :
    (basis H b).card ≤ (Fintype.card A + 1) * freeWidth (face H (L := L)) univ := by
  let t (y : A → L) : Fin (Fintype.card A + 1) := ⟨price b y,Nat.lt_succ_of_le (card_le_univ _)⟩
  have hh (i : Fin (Fintype.card A + 1)) :
      ((basis H b).filter (fun y => t y = i)).card ≤ freeWidth (face H (L := L)) univ := by
    have he : (basis H b).filter (fun y => t y = i) = basis H b ∩ layer b i.val := by
      ext
      simp [layer,t,Fin.ext_iff]
    rw [he]
    exact card_le_width (subset_univ _) (layer_private _ _ _)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← card_eq_sum_card_fiberwise (s := basis H b) (t := univ) (f := t)
      (fun _ _ => mem_univ _)] using sum_le_sum (s := univ) (fun i _ => hh i)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
