import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingTransfer

/-!
# Independent changes of coordinates for requests and offers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y X' Z' Y' : Type*} [Fintype X] [Fintype Z] [Fintype X'] [Fintype Z']
variable [Preorder Y] [Preorder Y']
variable {d : X → Y} {s : Z → Y} {d' : X' → Y'} {s' : Z' → Y'}
variable {p q : ℕ}

omit [Preorder Y] [Preorder Y'] in
theorem mass_recode (e : X ≃ X') (f : Y → Y')
    (hd : ∀ x, d' (e x) = f (d x)) (Q : Y' → Prop) :
    mass d' Q = mass d (Q ∘ f) := by
  rw [mass_sum,mass_sum]
  exact (Fintype.sum_equiv e _ _ (by intro x;simp [hd])).symm

theorem ExactFactor.recode (h : ExactFactor d s p q)
    (e : X ≃ X') (g : Z ≃ Z') (f : Y ≃o Y')
    (hd : ∀ x, d' (e x) = f (d x)) (hs : ∀ z, s' (g z) = f (s z)) :
    ExactFactor d' s' p q := by
  refine ⟨h.1,?_,?_⟩
  · intro Q hm
    rw [mass_recode e f hd,mass_recode g f hs]
    exact h.2.1 _ (hm.comp f.monotone)
  obtain ⟨Q,hm,hp,he⟩ := h.2.2
  refine ⟨Q ∘ f.symm,hm.comp f.symm.monotone,?_⟩
  rw [mass_recode e f hd,mass_recode g f hs]
  have hq : (Q ∘ f.symm) ∘ f = Q := by ext; simp
  rw [hq]
  exact ⟨hp,he⟩

theorem thresholds_iff :
    Thresholds d s ↔ ∀ t, mass d (t ≤ ·) ≤ mass s (t ≤ ·) := Iff.rfl

theorem Thresholds.recode (h : Thresholds d s)
    (e : X ≃ X') (g : Z ≃ Z') (f : Y ≃o Y')
    (hd : ∀ x, d' (e x) = f (d x)) (hs : ∀ z, s' (g z) = f (s z)) :
    Thresholds d' s' := by
  apply thresholds_iff.mpr
  intro t
  rw [mass_recode e f hd,mass_recode g f hs]
  have he : (t ≤ ·) ∘ f = (f.symm t ≤ ·) := by
    ext x
    exact f.symm_apply_le.symm
  rw [he]
  exact thresholds_iff.mp h _

theorem Thresholds.product (h : Thresholds d s) (h' : Thresholds d' s') :
    Thresholds (Prod.map d d') (Prod.map s s') := by
  rw [thresholds_iff]
  rintro ⟨a,b⟩
  change mass _ (fun x : Y × Y' => a ≤ x.1 ∧ b ≤ x.2) ≤ mass _ (fun x : Y × Y' => a ≤ x.1 ∧ b ≤ x.2)
  rw [mass_pair,mass_pair]
  exact Nat.mul_le_mul (thresholds_iff.mp h _) (thresholds_iff.mp h' _)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
