import Mettapedia.Combinatorics.WitnessRigidity.LabelAverage

/-!
# Simultaneous cuts under a pair collision bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*} [Fintype L] {g : Ω → Y → L} {t : ℕ}

variable [Fintype Ω] {K : Type*} [Fintype K]

theorem Collisions.total (h : Collisions g) (ht : 2 ≤ t) (hq : Fintype.card L = t+1)
    (U : Finset Y) (F : K → Finset Y) :
    (∑ w, ∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤
      Fintype.card Ω * (Fintype.card K * t^2) := by
  apply le_trans (sum_le_sum (s := univ) (fun w _ => incomplete_le g U F w))
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) (fun k _ => h.average ht hq (F k)))
  simp [mul_comm,mul_left_comm]

theorem Collisions.loss [Fintype Y] (h : Collisions g)
    (ht : 2 ≤ t) (hq : Fintype.card L = t+1) (F : K → Finset Y) :
    (∑ p : Ω × Y, tick (¬ Complete (g p.1) F p.2)) ≤
      Fintype.card Ω * (Fintype.card K * t^2) := by
  rw [Fintype.sum_prod_type]
  exact h.total ht hq univ F

theorem Collisions.reserve [Nonempty Ω] (h : Collisions g)
    (ht : 2 ≤ t) (hq : Fintype.card L = t+1) (U : Finset Y) (F : K → Finset Y) :
    ∃ w, U.card ≤ (U.filter (Complete (g w) F)).card + Fintype.card K * t^2 := by
  obtain ⟨w,hw⟩ : ∃ w, (∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤ Fintype.card K*t^2 := by
    by_contra! hbad
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
    simp only [sum_const,card_univ,smul_eq_mul] at hh
    exact (not_lt_of_ge (h.total ht hq U F)) hh
  rw [tick_sum] at hw
  refine ⟨w,?_⟩
  have := card_filter_add_card_filter_not (s := U) (Complete (g w) F)
  omega

theorem affine_improved {I : Type*} [Fintype I] [AddCommGroup L]
    (hq : 3 ≤ Fintype.card L) (S : K → Finset (Bits I))
    (hu : Fintype.card K * (Fintype.card L - 1)^2 < 2^Fintype.card I) :
    ∃ (w : Seed I L) (d : Bits I), Complete (label w) S d := by
  have he : Fintype.card L = Fintype.card L - 1 + 1 := by omega
  obtain ⟨w,hw⟩ := ((regular (I := I) (L := L)).collisions he).reserve (by omega) he univ S
  rw [card_univ] at hw
  have hc : Fintype.card (Bits I) = 2^Fintype.card I := by simp [Bits]
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (univ.filter (Complete (label w) S)).card by omega)
  exact ⟨w,d,(mem_filter.mp hd).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
