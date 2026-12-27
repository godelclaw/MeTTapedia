import Mettapedia.Combinatorics.WitnessRigidity.CoverChoiceExact

/-!
# The read cost of preserving budgeted witnesses

A request names a continuation and a threshold in a preorder. Success
means serving at least one active request, or reporting that the whole
menu cannot serve any of them. The protocol is chosen for the menu
before seeing the active requests.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
open Finset Priced RoundCapacity
open scoped Classical

variable {X Y V W P : Type*} {n m k : ℕ} {s d t : Finset W}

variable [Preorder P] {R : W → X → Prop} {p : W → X → P} {b : List ℕ}
  {F : (Set (X × P) → Bool) → Prop} {allowed : Set (X × P) → Prop}

/-- An acceptable witness at a particular threshold. -/
def affordable (R : W → X → Prop) (p : W → X → P) (w : W) (u : X × P) :=
  R w u.1 ∧ p w u.1 ≤ u.2

theorem represents_iff :
    Represents (affordable R p) s d ↔ Covers R p s d := by
  constructor
  · intro h w hw x r
    exact h w hw (x, p w x) ⟨r, le_rfl⟩
  · rintro h w hw ⟨x, b⟩ ⟨r, le⟩
    obtain ⟨v, hv, ok, l⟩ := h w hw x r
    exact ⟨v, hv, ok, l.trans le⟩

theorem price_iff (mono : ∀ f, F f → MonotoneBit f)
    (inc : ∀ f, Pool (affordable R p) s f → F f)
    (inputs : ∀ U, Set.Finite U → allowed U) (budget : List ℕ → Prop) :
    Selects (affordable R p) s F allowed budget ↔
      ∃ b, budget b ∧ Small R p s (capacity b - 1) := by
  rw [finite_iff mono inc inputs]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  have := capacity_pos b
  constructor
  · rintro ⟨t, ht, rep, bound⟩
    exact ⟨t, ht, by omega, represents_iff.mp rep⟩
  rintro ⟨t, ht, bound, rep⟩
  exact ⟨t, ht, represents_iff.mpr rep, by omega⟩

/-- All monotone queries suffice exactly as often as pool tests. -/
theorem finite_mono_iff_all_pools (R : W → X → Prop) (p : W → X → P)
    (s : Finset W) (budget : List ℕ → Prop) :
    Selects (affordable R p) s MonotoneBit Set.Finite budget ↔
      Selects (affordable R p) s (Pool (affordable R p) s) (fun _ => True) budget := by
  rw [price_iff (fun _ h => h) pool_mono (fun _ h => h),
    price_iff pool_mono (fun _ h => h) (fun _ _ => True.intro)]

theorem width_iff (R : W → X → Prop) (p : W → X → P) (t : Finset W) (b : List ℕ) :
    (∀ s ⊆ t, Selects (affordable R p) s MonotoneBit Set.Finite (· = b)) ↔
      width R p t < capacity b := by
  have pos := capacity_pos b
  rw [show width R p t < capacity b ↔ width R p t ≤ capacity b - 1 by omega, width_spec]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [price_iff (fun _ h => h) pool_mono (fun _ h => h)]
  simp

/-- The worst menu forces a single permitted schedule that suffices
for every submenu, even with no closure assumptions on schedules. -/
theorem uniform_iff (R : W → X → Prop) (p : W → X → P) (t : Finset W)
    (budget : List ℕ → Prop) :
    (∀ s ⊆ t, Selects (affordable R p) s MonotoneBit Set.Finite budget) ↔
      ∃ b, budget b ∧ width R p t < capacity b := by
  constructor
  · intro h
    obtain ⟨s, sub, priv, size⟩ := width_attained R p t
    obtain ⟨b, hb, d, hd, bound, rep⟩ :=
      (price_iff (fun _ h => h) pool_mono (fun _ h => h) budget).mp (h s sub)
    have le := card_le_card (priv.forced hd rep)
    have := capacity_pos b
    exact ⟨b, hb, by omega⟩
  rintro ⟨b, hb, ok⟩ s sub
  have := capacity_pos b
  exact (price_iff (fun _ h => h) pool_mono (fun _ h => h) budget).mpr
    ⟨b, hb, width_spec.mp (by omega) s sub⟩

theorem rounds_iff (R : W → X → Prop) (p : W → X → P) (t : Finset W)
    {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (∀ s ⊆ t, Selects (affordable R p) s MonotoneBit Set.Finite
      (fun b => b.length ≤ r ∧ b.sum ≤ k)) ↔ width R p t < optimum r k := by
  rw [uniform_iff]
  constructor
  · rintro ⟨b, ⟨len, cost⟩, cap⟩
    exact cap.trans_le (optimal hr len cost).1
  intro small
  obtain ⟨len, cost, _⟩ := schedule_spec hr k
  exact ⟨schedule r k, ⟨len.le, cost.le⟩, (schedule_capacity r k).symm ▸ small⟩

/-- An obstruction stated at the level of private continuations. -/
theorem private_iff (R : W → X → Prop) (p : W → X → P) (t : Finset W) (b : List ℕ) :
    (∀ s ⊆ t, Selects (affordable R p) s MonotoneBit Set.Finite (· = b)) ↔
      ∀ s ⊆ t, Private R p s → s.card < capacity b := by
  rw [width_iff]
  constructor
  · exact fun h s sub priv => (width_le_iff.mp le_rfl s sub priv).trans_lt h
  intro h
  obtain ⟨s, sub, priv, size⟩ := width_attained R p t
  exact size ▸ h s sub priv

end Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
