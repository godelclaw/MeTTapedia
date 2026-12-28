import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityInduction
import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityValue

/-!
# Every permitted price support has a single extremal test per subset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

omit [Fintype I] in
theorem indicator (r : E → A → I) (w : E → ℝ) (s : Finset I) :
    damage r w (cut s (fun _ => 1)) = inside r w s := by
  have he := damage_layer r w (p := fun _ => 1) (u := 1) (s := s)
    (fun _ => zero_le_one) (fun _ _ => le_rfl)
  have hz : damage r w (rest s (fun _ => 1) 1) = 0 := by
    simp [damage,low,rest]
  rwa [hz,zero_add,one_mul] at he

def Checks (r : E → A → I) (w : E → ℝ) (ε : I → ℝ) (P : Finset I → Prop) : Prop :=
  ∀ s, P s → ∀ p, (∀ i, 0 ≤ p i) →
    value (fine r w) s p ≤ value (coarse (fine r w) (observe Prod.fst)) s p + cost s p ε

theorem checks_iff (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e)
    {P : Finset I → Prop} (hd : ∀ s, P s → ∀ t ⊆ s, P t) :
    Checks r w ε P ↔ ∀ s, P s → inside r w s ≤ ∑ i ∈ s, ε i := by
  constructor
  · intro h s hs
    have hh := (price_test ha hw s (p := fun _ => 1) (fun _ => zero_le_one)).mp
      (h s hs _ (fun _ => zero_le_one))
    simpa [indicator,cost] using hh
  intro h s hs p hp
  exact (price_test ha hw s hp).mpr (sum_layers (fun t ht => h t (hd s hs t ht)) hp)

theorem sparse_iff (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (k : ℕ) :
    Checks r w ε (fun s => s.card ≤ k) ↔ ∀ s : Finset I, s.card ≤ k →
      inside r w s ≤ ∑ i ∈ s, ε i :=
  checks_iff ha hw fun _ h _ g => (card_le_card g).trans h

theorem transfer (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) :
    Transfers (fine r w) (coarse (fine r w) (observe Prod.fst)) ε ↔
      ∀ s, inside r w s ≤ ∑ i ∈ s, ε i := by
  rw [transfer_iff]
  simpa [Checks] using (checks_iff ha hw (ε := ε) (P := fun _ => True) (by simp))

theorem density (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (ρ : ℝ) :
    Transfers (fine r w) (coarse (fine r w) (observe Prod.fst)) (fun _ => ρ) ↔
      ∀ s : Finset I, s.Nonempty → inside r w s / s.card ≤ ρ := by
  rw [transfer ha hw]
  constructor
  · intro h s hs
    apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hs : 0 < (s.card : ℝ))).mpr
    simpa [mul_comm] using h s
  intro h s
  rcases s.eq_empty_or_nonempty with h0|hne
  · simp [h0,inside]
  have hh := (div_le_iff₀ (by exact_mod_cast card_pos.mpr hne : 0 < (s.card : ℝ))).mp (h s hne)
  simpa [mul_comm] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
