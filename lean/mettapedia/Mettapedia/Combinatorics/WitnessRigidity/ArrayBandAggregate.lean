import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandCharge

/-!
# Adding consecutive windows and deferring all columns above the cutoff
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}


def fees (b u l : ℕ) (ρ : ℝ) :=
  ∑ j ∈ range l, rent b u (ρ*b^2*j)

theorem low_windows (hv : Recognizes V u) (hb : 2 ≤ b) (hu : b ≤ u)
    (hh : 4*((b*b^2)^2)^2 ≤ d) (hp : 0 ≤ ρ) (h : Window V G d (l*b^2)) :
    Deferred V G u ((∑ i ∈ G, charge V d b ρ i)+fees b u l ρ) := by
  induction l generalizing G with
  | zero =>
    have he : G = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := h.lower i hi
      have := h.upper i hi
      omega
    subst G
    exact Deferred.defer (by simp [fees])
  | succ l ih =>
    let T := G.filter fun i => (column V i).card < d+l*b^2
    have hs : T ⊆ G := filter_subset ..
    have hl : Window V T d (l*b^2) :=
      ⟨fun i hi => h.lower i (hs hi),fun _ hi => (mem_filter.mp hi).2⟩
    have hr : Window V (G \ T) (d+l*b^2) (b^2) := by
      constructor
      · intro i hi
        obtain ⟨hi,he⟩ := mem_sdiff.mp hi
        exact le_of_not_gt fun hh => he (mem_filter.mpr ⟨hi,hh⟩)
      intro i hi
      have he := h.upper i (mem_sdiff.mp hi).1
      rwa [Nat.succ_mul,← add_assoc] at he
    have he := (priced_window hr hv hb hu hh hp).union (ih hl)
    rw [sdiff_union_of_subset hs] at he
    apply he.mono
    unfold fees
    rw [sum_range_succ,← sum_sdiff hs]
    linarith

theorem aggregate (hv : Recognizes V u) (hb : 2 ≤ b) (hu : b ≤ u)
    (hh : 4*((b*b^2)^2)^2 ≤ d) (hp : 0 ≤ ρ) (h : ∀ i ∈ G, d ≤ (column V i).card)
    (hl : 1 ≤ ρ*b^2*l) :
    Deferred V G u ((∑ i ∈ G, charge V d b ρ i)+fees b u l ρ) := by
  let T := G.filter fun i => (column V i).card < d+l*b^2
  have hs : T ⊆ G := filter_subset ..
  have hw : Window V T d (l*b^2) :=
    ⟨fun i hi => h i (hs hi),fun _ hi => (mem_filter.mp hi).2⟩
  have hr : Deferred V (G \ T) u (∑ i ∈ G \ T, charge V d b ρ i) := by
    apply Deferred.defer
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hm⟩ := mem_sdiff.mp hi
    have he : d+l*b^2 ≤ (column V i).card :=
      le_of_not_gt fun hc => hm (mem_filter.mpr ⟨hi,hc⟩)
    have ht : (b:ℝ)^2*l ≤ excess V d i := by
      rw [mul_comm]
      exact_mod_cast (show l*b^2 ≤ excess V d i by unfold excess; omega)
    unfold charge
    linarith [mul_le_mul_of_nonneg_left ht hp,show (0:ℝ) ≤ 4/b by positivity]
  have he := hr.union (low_windows hv hb hu hh hp hw)
  rw [sdiff_union_of_subset hs,← add_assoc,sum_sdiff hs] at he
  exact he

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
