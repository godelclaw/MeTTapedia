import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureTwin

/-!
# Sharp information and test cost for all total orders
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {n : ℕ}

def labels (n : ℕ) := records (ranked (n := n)) univ

theorem double {X : Type*} [Fintype X] (B : X → (I → ℝ) → Prop)
    (h : ∀ x, ∃ y, x ≠ y ∧ ∀ z, shapes (B x) = shapes (B z) ↔ z = x ∨ z = y) :
    (records B univ).card = Fintype.card X / 2 := by
  have hh : Set.MapsTo (fun x => shapes (B x)) (↑(univ : Finset X)) ↑(records B univ) :=
    fun x _ => mem_image_of_mem _ (mem_univ x)
  have he := card_eq_sum_card_fiberwise hh
  have hf : Fintype.card X = (records B univ).card * 2 := by
    rw [← card_univ,he,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    obtain ⟨y,hy,heq⟩ := h x
    apply card_eq_two.mpr
    refine ⟨x,y,hy,?_⟩
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    rw [eq_comm (a := shapes (B z)),heq]
  rw [hf,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem number (n : ℕ) : (labels (n+2)).card = (n+2).factorial / 2 := by
  have hh := double (ranked (n := n+2))
    (fun p => ⟨flip p,(flip_ne p).symm,fun _ => pair_iff⟩)
  rw [Fintype.card_perm,Fintype.card_fin] at hh
  exact hh

theorem order_charge {Z : Type*} [Fintype Z] {k : ℕ}
    (T : Z → Finset (Equiv.Perm (Fin (n+2)))) (F : Z → Finset (Fin (n+2) → ℝ))
    (hT : ∀ p, ∃ z, p ∈ T z)
    (hF : ∀ z, Menu (pool ranked (T z)) (F z)) (hk : ∀ z, (F z).card ≤ k) :
    (n+2).factorial / 2 * 2 ^ (n+1) ≤ Fintype.card Z * 2 ^ k := by
  have hh := advice (B := ranked) (fun _ => stable _) ranked_levels T F hT hF hk
  have hd : (Icc 2 (n+2)).card = n+1 := by rw [Nat.card_Icc]; omega
  rw [hd] at hh
  rw [← number]
  exact hh

theorem order_optimal (n : ℕ) :
    ∃ (T : ↥(labels (n+2)) → Finset (Equiv.Perm (Fin (n+2))))
      (F : ↥(labels (n+2)) → Finset (Fin (n+2) → ℝ)),
      (∀ p, ∃ z, p ∈ T z) ∧ (∀ z, Menu (pool ranked (T z)) (F z)) ∧
        ∀ z, (F z).card = n+1 := by
  have hd : (Icc 2 (n+2)).card = n+1 := by rw [Nat.card_Icc]; omega
  rw [← hd]
  exact attainable (B := ranked) (fun _ => stable _) ranked_levels

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
