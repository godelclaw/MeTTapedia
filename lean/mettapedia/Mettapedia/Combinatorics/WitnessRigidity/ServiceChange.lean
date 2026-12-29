import Mettapedia.Combinatorics.WitnessRigidity.ServiceVariant

/-!
# Exact localization and sharing laws for matches on product rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

theorem indexed_shared (hr : ∀ x, ∃ z, R x z) (hk : 0 ≤ k)
    (hi : Indexed R S k n m) : SharedCost R S k n m := by
  obtain ⟨r,w,P,h,ha⟩ := has_prices hr
  exact (shared_cost_iff h ha S hk).mpr ((indexed_iff h ha S hk).mp hi).global

theorem shared_indexed (hr : ∀ x, ∃ z, R x z) (hk : 0 < k)
    (hs : SharedCost R S k n m) :
    0 < m ∧ Indexed R S k n (max m 2) := by
  obtain ⟨r,w,P,h,ha⟩ := has_prices hr
  have hc := (shared_cost_iff h ha S hk.le).mp hs
  exact ⟨hc.positive h.nonneg (old_order h ha),(indexed_iff h ha S hk.le).mpr
    (hc.local h.nonneg (old_order h ha) (old_wait ha) hk).affordable⟩

theorem indexed_local (hr : ∀ x, ∃ z, R x z) (hk : 0 < k)
    (hi : Indexed R S k n m) :
    ∃ σ : Policy n Z, (edits σ).card ≤ min m (limit n (Fintype.card Z)) ∧
      Localized σ ∧ Better (joint n R) (mixed R S σ) k := by
  obtain ⟨r,w,P,h,ha⟩ := has_prices hr
  have hc := (indexed_iff h ha S hk.le).mp hi
  have hl : LocalCost (arrows P R) (arrows P S) w k n (min m (limit n (Fintype.card Z))) := by
    rcases le_total m (limit n (Fintype.card Z)) with hle|hle
    · rw [min_eq_left hle]
      exact (local_iff h.nonneg (old_order h ha) (old_wait ha) hk).mp hc
    rw [min_eq_right hle]
    exact hc.limit h.nonneg (old_order h ha) (old_wait ha) hk
  obtain ⟨σ,hσ,hd,hl⟩ := hl
  exact ⟨σ,hσ,hl,(mixed_iff h ha S hk.le σ).mpr hd⟩

theorem full_local (hr : ∀ x, ∃ z, R x z) (he : R ≤ S) (hk : 0 < k)
    (hb : Better (joint n R) (joint n S) k) :
    ∃ σ : Policy n Z, (edits σ).card ≤ limit n (Fintype.card Z) ∧
      Localized σ ∧ Better (joint n R) (mixed R S σ) k := by
  have hg : shared R S univ = S := by
    funext x z
    simp [shared,or_iff_right_of_imp (he x z)]
  have hs : SharedCost R S k n (Fintype.card Z) :=
    ⟨univ,card_univ.le,by rwa [hg]⟩
  obtain ⟨σ,hσ,hl,hh⟩ := indexed_local hr hk (shared_indexed hr hk hs).2
  exact ⟨σ,hσ.trans (min_le_right _ _),hl,hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
