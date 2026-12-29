import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingOptimumRatio

/-!
# Independent products multiply the exact price before rounding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y X' Z' Y' : Type*} [Fintype X] [Fintype Z] [Fintype X'] [Fintype Z']
variable [Preorder Y] [Preorder Y']
variable {d : X → Y} {s : Z → Y} {d' : X' → Y'} {s' : Z' → Y'}
variable {p q p' q' : ℕ}

omit [Preorder Y] [Preorder Y'] in
theorem mass_left (d : X → Y) (d' : X' → Y') (Q : Y × Y' → Prop) :
    mass (Prod.map d d') Q = ∑ x, mass d' (fun y' => Q (d x,y')) := by
  simp only [mass_sum,Fintype.sum_prod_type,Prod.map_apply]

omit [Preorder Y] [Preorder Y'] in
theorem mass_right (d : X → Y) (d' : X' → Y') (Q : Y × Y' → Prop) :
    mass (Prod.map d d') Q = ∑ x', mass d (fun y => Q (y,d' x')) := by
  rw [mass_left]
  simp only [mass_sum]
  rw [sum_comm]

omit [Preorder Y] [Preorder Y'] in
theorem mass_pair (d : X → Y) (d' : X' → Y') (Q : Y → Prop) (Q' : Y' → Prop) :
    mass (Prod.map d d') (fun a => Q a.1 ∧ Q' a.2) = mass d Q * mass d' Q' := by
  unfold mass
  rw [← card_product]
  congr 1
  ext
  simp

theorem Factor.product (h : Factor d s p q) (h' : Factor d' s' p' q') :
    Factor (Prod.map d d') (Prod.map s s') (p*p') (q*q') := by
  intro Q hm
  have h₁ : mass (Prod.map d d') Q * q ≤ mass (Prod.map s d') Q * p := by
    rw [mass_right,mass_right,sum_mul,sum_mul]
    exact sum_le_sum fun _ _ => h _ (fun _ _ hle => hm (Prod.mk_le_mk.mpr ⟨hle,le_rfl⟩))
  have h₂ : mass (Prod.map s d') Q * q' ≤ mass (Prod.map s s') Q * p' := by
    rw [mass_left,mass_left,sum_mul,sum_mul]
    exact sum_le_sum fun _ _ => h' _ (fun _ _ hle => hm (Prod.mk_le_mk.mpr ⟨le_rfl,hle⟩))
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right q' h₁).trans
  rw [mul_right_comm,mul_comm p p',← mul_assoc]
  exact Nat.mul_le_mul_right _ h₂

theorem ExactFactor.product (h : ExactFactor d s p q) (h' : ExactFactor d' s' p' q') :
    ExactFactor (Prod.map d d') (Prod.map s s') (p*p') (q*q') := by
  refine ⟨Nat.mul_pos h.1 h'.1,h.2.1.product h'.2.1,?_⟩
  obtain ⟨Q,hm,hu,he⟩ := h.2.2
  obtain ⟨Q',hm',hu',he'⟩ := h'.2.2
  refine ⟨fun a => Q a.1 ∧ Q' a.2,fun _ _ ht hh => ⟨hm ht.1 hh.1,hm' ht.2 hh.2⟩,?_⟩
  rw [mass_pair,mass_pair]
  refine ⟨Nat.mul_pos hu hu',?_⟩
  rw [mul_mul_mul_comm,he,he',mul_mul_mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
