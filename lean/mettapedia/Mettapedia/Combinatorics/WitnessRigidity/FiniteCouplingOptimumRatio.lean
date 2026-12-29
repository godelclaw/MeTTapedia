import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingFactor

/-!
# The sharp ratio is attained by an increasing test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ}

theorem fractional :
    Factor d s p q ↔ Routes (fun x : X × Fin q => d x.1) s (fun _ => p) := by
  rw [factor_one]
  have he (Q : Y → Prop) :
      mass (fun x : X × Fin q => d x.1) Q = mass d Q * q := by
    have hh : (univ.filter (fun x : X × Fin q => Q (d x.1))) =
        (univ.filter (fun x => Q (d x))) ×ˢ (univ : Finset (Fin q)) := by ext; simp
    rw [mass,hh,card_product,card_univ,Fintype.card_fin];rfl
  unfold Factor
  simp_rw [he,mul_one]

/-- Every request can be served in isolation. Then the exact ratio for
arbitrary simultaneous service is attained on a finite sample. -/
theorem attained_ratio [Nonempty Z] (h : ∀ x, ∃ z, d x ≤ s z) :
    ∃ p q, ExactFactor d s p q := by
  let S := (range (Fintype.card X + 1) ×ˢ range (Fintype.card Z + 1)).filter
    (fun r => 0 < r.2 ∧ ∃ Q : Y → Prop, Monotone Q ∧ mass d Q = r.1 ∧ mass s Q = r.2)
  have he (Q : Y → Prop) (hm : Monotone Q) (hp : 0 < mass s Q) :
      (mass d Q,mass s Q) ∈ S := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),
      mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))⟩,hp,Q,hm,rfl,rfl⟩
  have hn : S.Nonempty :=
    ⟨_,he (fun _ => True) (fun _ _ _ _ => trivial) (by simp [mass,Fintype.card_pos])⟩
  obtain ⟨⟨p,q⟩,hs,hh⟩ := S.exists_max_image (fun r => (r.1 : ℚ)/r.2) hn
  obtain ⟨hq,Q,hm,h₁,h₂⟩ := (mem_filter.mp hs).2
  change 0 < q at hq
  change mass s Q = q at h₂
  change mass d Q = p at h₁
  refine ⟨p,q,hq,?_,Q,hm,h₂.symm ▸ hq,by rw [h₁,h₂,mul_comm]⟩
  intro P hu
  by_cases hp : 0 < mass s P
  · have hl : (mass d P : ℚ)/mass s P ≤ (p : ℚ)/q := hh _ (he P hu hp)
    rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hq),mul_comm (p : ℚ)] at hl
    exact_mod_cast hl
  have hz : mass d P = 0 := by
    by_contra ht
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    obtain ⟨z,hz⟩ := h x
    exact hp (card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hu hz (mem_filter.mp hx).2⟩⟩)
  simp [hz]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
