import Mettapedia.Combinatorics.WitnessRigidity.TangentProfile

/-!
# A low-rank derivative at every sparse legal input
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

theorem drop (q : Quadratic Q) (s : Exact Q)
    {x b : Vec I} (v : Valid x b) (small : Clash.supportSize x + finrank F Z < Fintype.card I) :
    ∃ z, rank q (x,b,z) < 2 * finrank F Z := by
  obtain ⟨n,e,l,k⟩ := profile q s x b
  obtain ⟨w,a⟩ := (s x b).mpr v
  by_contra! h
  have cap (z) : (3:ℕ)^defect q (x,b,z) ≤ 3^(Fintype.card I - finrank F Z) :=
    Nat.pow_le_pow_right (by decide) (by have := rank_defect q (x,b,z); have := h z; omega)
  have f : (3:ℕ)^Clash.supportSize x < 3^(Fintype.card I - finrank F Z) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have t : n w < 3^(Fintype.card I - finrank F Z) := by
    have := cap w
    have := k w a
    omega
  have r : (∑ z, n z) < ∑ _ : Z, 3^(Fintype.card I - finrank F Z) :=
    sum_lt_sum (fun z _ => (l z).trans (cap z)) ⟨w,mem_univ _,t⟩
  rw [e,sum_const,card_univ,smul_eq_mul,Energy.pow_card Z,← pow_add,
    Nat.add_sub_of_le (by omega)] at r
  exact r.false

theorem origin (q : Quadratic Q) (s : Exact Q) (h : finrank F Z < Fintype.card I) :
    ∃ z, rank q (0,0,z) < 2 * finrank F Z := by
  apply drop q s (by simp [Valid])
  have e : Clash.supportSize (0 : Vec I) = 0 := by unfold Clash.supportSize Clash.active; simp
  simpa only [e,zero_add] using h

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
