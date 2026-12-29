import Mettapedia.Combinatorics.WitnessRigidity.ServiceRepairTest

/-!
# Unique offers determine both the price profile and all capacity deficits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

def partitions (R : X → Z → Prop) := ∀ x, ∃! z, R x z

def loadAt (R : X → Z → Prop) (z : Z) := ((offers R z).card : ℚ)

omit [Fintype Z] in
theorem load_sum (R : X → Z → Prop) (z : Z) :
    loadAt R z = ∑ x, if R x z then (1:ℚ) else 0 := by
  simp [loadAt,offers]

theorem partitions.prices (h : partitions R) : ∃ r, Profile ask (offers R) r (loadAt R) := by
  obtain ⟨r,w,P,hp,ha⟩ := has_prices (R := R) (fun x => (h x).exists)
  have he (x z) : P x z = if R x z then 1 else 0 := by
    have hh (t) (ht : ¬R x t) : P x t = 0 :=
      le_antisymm (not_lt.mp fun hi => ht (offered.mp (ha.support x t hi))) (ha.nonneg x t)
    split
    · next hz =>
      rw [← ha.row x,sum_eq_single z]
      · intro t _ ht
        exact hh _ fun he => ht ((h x).unique he hz)
      simp
    · next hz => exact hh _ hz
  have hw : w = loadAt R := by
    funext z
    rw [load_sum,← ha.column]
    exact sum_congr rfl fun x _ => he x z
  exact ⟨r,hw ▸ hp⟩

theorem better_load (h : partitions R) (h' : partitions S) (hk : 0 ≤ k) :
    Better R S k ↔ excess (loadAt S) k < excess (loadAt R) k := by
  obtain ⟨r,hp⟩ := h.prices
  obtain ⟨s,hq⟩ := h'.prices
  constructor
  · rintro ⟨u,hu⟩
    rw [← hq.attains hk]
    exact (hu _).trans_le (hp.upper _ _)
  intro hl
  exact ⟨high r k,fun v => (hq.upper k v).trans_lt (hl.trans_eq (hp.attains hk).symm)⟩

theorem load_slots (h : partitions R) (k b : ℕ) :
    Shortfall ask (offers R) k b ↔ excess (loadAt R) k ≤ b := by
  obtain ⟨r,hp⟩ := h.prices
  exact hp.shortfall k b

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
