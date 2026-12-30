import Mettapedia.Combinatorics.WitnessRigidity.AddressMixSpan

/-!
# Counting arbitrary fibers after deleting most coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable [Fintype Y] {U : Finset Y}

theorem at_most_two {A : Type} [Zero A] [Fintype A]
    (he : ∀ a b : A, a ≠ 0 → b ≠ 0 → a = b) : Fintype.card A ≤ 2 := by
  by_cases h : ∃ a : A, a ≠ 0
  · obtain ⟨a,ha⟩ := h
    have hh : (univ : Finset A) ⊆ {0,a} := by
      intro b _
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr fun hb => he _ _ hb ha
    rw [← card_univ]
    exact (card_le_card hh).trans ((card_insert_le ..).trans_eq (by simp))
  push Not at h
  have hh : (univ : Finset A) ⊆ {0} := fun a _ => mem_singleton.mpr (h a)
  rw [← card_univ]
  exact (card_le_card hh).trans (by simp)

variable [Fintype V]

theorem Balanced.width (h : Balanced u d) (hu : 175*d ≤ U.card) :
    Fintype.card (LinearMap.ker (combine u U)) * Fintype.card V ≤
      2 * Fintype.card (Y → 𝔽) := by
  let _ := dualType V
  let T := LinearMap.range (combine u U)
  have he : Fintype.card T.dualAnnihilator ≤ 2 := at_most_two (h.kernel hu)
  have hh : Fintype.card (LinearMap.ker (combine u U)) * Fintype.card V =
      Fintype.card T.dualAnnihilator * Fintype.card (Y → 𝔽) := by
    rw [Module.card_eq_pow_finrank (K := 𝔽) (V := LinearMap.ker (combine u U)),
      Module.card_eq_pow_finrank (K := 𝔽) (V := V),
      Module.card_eq_pow_finrank (K := 𝔽) (V := T.dualAnnihilator),
      Module.card_eq_pow_finrank (K := 𝔽) (V := Y → 𝔽),← pow_add,← pow_add]
    have hx : Module.finrank 𝔽 T + Module.finrank 𝔽 (LinearMap.ker (combine u U)) =
        Module.finrank 𝔽 (Y → 𝔽) := LinearMap.finrank_range_add_finrank_ker _
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq T
    congr 1
    omega
  rw [hh]
  exact Nat.mul_le_mul_right _ he

theorem Balanced.count (h : Balanced u d) (hu : 175*d ≤ U.card) (S : Finset (Y → 𝔽))
    (hf : ∀ x ∈ S, ∀ y ∈ S, combine u U x = combine u U y) :
    S.card * Fintype.card V ≤ 2 * Fintype.card (Y → 𝔽) := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    let e (y : S) : LinearMap.ker (combine u U) :=
      ⟨y.val - x,LinearMap.mem_ker.mpr (by rw [map_sub,hf _ y.property _ hx,sub_self])⟩
    have hi : Function.Injective e := by
      intro a b hab
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hab))
    have hh := Fintype.card_le_of_injective e hi
    rw [Fintype.card_coe] at hh
    exact (Nat.mul_le_mul_right _ hh).trans (h.width hu)
  simp [not_nonempty_iff_eq_empty.mp he]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
