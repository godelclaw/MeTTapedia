import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceWidth

/-!
# A single family attains both the local and the global lower bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
/-- The verifier may even be redesigned with a different acceptable relation
on the same names, subject to the same multiplicity and decision. -/
theorem sharp (hm : Fintype.card B ≤ Fintype.card J) (hr : 2 ≤ Fintype.card B) :
    Certifies (yes (J := J) (B := B)) ok (Fintype.card B) ∧
    Checks (ok (J := J) (B := B)) checkName (Fintype.card B) ∧
    (∃ u : J × B → Finset (Site J B), FixedChecks ok u ∧
      ∀ w, (u w).card = Fintype.card B + 1) ∧
    (∀ V : Data J B → J × B → Prop, Certifies yes V (Fintype.card B) →
      (∀ r (p : J × B → Strategy (Site J B) Bool), Checks V p r → Fintype.card B ≤ r) ∧
      (∀ u, FixedChecks V u → ∃ w, Fintype.card B + 1 ≤ (u w).card)) ∧
    (∀ k d, Affordable J B k d ↔ Bounds (Fintype.card J) (Fintype.card B) k d) := by
  let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨sound,fun x hx => ?_⟩,check_width hr,fixed_ok,?_,fun _ _ => frontier (hr.trans hm) hr⟩
  · simpa [number,min_eq_right hm] using many x hx
  exact fun _ h => ⟨fun _ _ => adaptive_width h,fun _ => static_width h⟩

theorem two_reads (hm : 2 ≤ Fintype.card J) (d : ℕ) :
    Checks (ok (J := J) (B := Bool)) checkName 2 ∧
    (∀ x : Data J Bool, yes x = true → 2 ≤ number x) ∧
    (Affordable J Bool 1 d ↔ 2 * Fintype.card J - 1 ≤ d) := by
  refine ⟨check_width (by simp),fun x hx => ?_,?_⟩
  · simpa [min_eq_right hm] using many x hx
  rw [price_one hm (by simp),Fintype.card_bool]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
