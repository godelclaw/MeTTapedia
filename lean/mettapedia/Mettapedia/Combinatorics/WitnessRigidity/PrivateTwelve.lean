import Mettapedia.Combinatorics.WitnessRigidity.PrivatePacking

/-!
# At least twelve classes for private one-bit observations on six bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section


variable {A C V : Type*} [Fintype A] [Fintype C]

theorem partition_lower (ha : Fintype.card A = 6) (c : Bits A → C)
    (h : ∀ i, IsolatedBits (univ.filter fun x => c x = i)) :
    12 ≤ Fintype.card C := by
  let U (i : C) := univ.filter (fun x => c x = i)
  let T := univ.filter (fun i : C => (U i).card = 6)
  have he (i : C) : ∃ p, i ∈ T → U i = star p := by
    by_cases hi : i ∈ T
    · have hh : (U i).card = 6 := (mem_filter.mp hi).2
      obtain ⟨p,hp⟩ := maximal_star (h i) (by change 3 ≤ (U i).card;omega) (hh.trans ha.symm)
      exact ⟨p,fun _ => hp⟩
    exact ⟨fun _ => false,fun hn => (hi hn).elim⟩
  choose p hp using he
  have ht : T.card ≤ 8 := by
    apply star_packing (f := p) ha
    intro i hi j hj hn
    rw [← hp i hi,← hp j hj]
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hn ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hu (i : C) : (U i).card ≤ 5 + if i ∈ T then 1 else 0 := by
    have hh : (U i).card ≤ Fintype.card A := single_bound (by omega) (h i)
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]; omega
    · have : (U i).card ≠ 6 := fun he' => hi (mem_filter.mpr ⟨mem_univ _,he'⟩)
      rw [ite_eq_right hi]; omega
  have hb := sum_le_sum (s := univ) (fun i _ => hu i)
  have hc : (∑ i, (U i).card) = 64 := by
    unfold U
    rw [← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := c)
      (fun _ _ => mem_univ _)]
    simp [Bits,ha]
  rw [hc,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← card_eq_sum] at hb
  have hh : univ.filter (fun i => i ∈ T) = T := by ext; simp
  rw [hh] at hb
  omega

theorem twelve (ha : Fintype.card A = 6) {e : Bits A → V} {F : C → Finset V}
    (h : Exhausts (oneBit A) e F) : 12 ≤ Fintype.card C := by
  obtain ⟨U,hu,hp⟩ := private_cover h
  choose c hc using hu
  refine partition_lower ha c (fun i => private_bits.mp ((hp i).mono ?_))
  intro x hx
  exact (mem_filter.mp hx).2 ▸ hc x

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
