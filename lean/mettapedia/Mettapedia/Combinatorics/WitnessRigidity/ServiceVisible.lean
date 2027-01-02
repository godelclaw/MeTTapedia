import Mettapedia.Combinatorics.WitnessRigidity.ServiceSeparation

/-!
# Which added matches can be detected after repetition?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}

theorem excess_nonneg (w : Z → ℚ) (k : ℚ) : 0 ≤ excess w k :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem Profile.cold (h : Profile d s r w) (hc : ∀ z, w z ≤ 1) (n : ℕ)
    {k : ℚ} (hk : 1 ≤ k) : excess (weight n w) k = 0 := by
  apply sum_eq_zero
  intro t _
  exact max_eq_right (sub_nonpos.mpr ((prod_le_one₀ (fun i _ => h.nonneg (t i))
    (fun i _ => hc (t i))).trans hk))

theorem Profile.visible_only (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') {n : ℕ} (ht : Visible X Z w w' n) :
    (∃ z, 1 < w z) ∧ ∃ x z, d' x ≤ s' z ∧ w z < r x := by
  obtain ⟨k,hk,_,ht⟩ := ht
  constructor
  · by_contra! hh
    rw [h.cold hh n (by exact_mod_cast (show 1 ≤ k by omega))] at ht
    exact ht.not_ge (excess_nonneg _ _)
  by_contra! hh
  have hw := (h'.unique (h.nested he hh)).2
  rw [hw] at ht
  exact lt_irrefl _ ht

theorem Profile.visible_iff (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') :
    (∃ n, Visible X Z w w' n) ↔
      (∃ z, 1 < w z) ∧ ∃ x z, d' x ≤ s' z ∧ w z < r x := by
  refine ⟨fun ⟨_,ht⟩ => h.visible_only he h' ht,?_⟩
  rintro ⟨hu,x,z,hxz,hx⟩
  obtain ⟨n,hn⟩ := h.amplify he h' hu hxz hx
  exact ⟨n,hn n le_rfl⟩

theorem Profile.integral_value (h : Profile d s r w) (k : ℕ) :
    ∃ b : ℕ, excess w k = b := by
  let u := high r k
  let c := (access d s u).card
  have he : excess w k = (u.card : ℚ) - k*c := (h.attains (Nat.cast_nonneg k)).symm
  have hl := excess_nonneg w k
  rw [he,sub_nonneg] at hl
  refine ⟨u.card-k*c,?_⟩
  rw [he,Nat.cast_sub (show k*c ≤ u.card by exact_mod_cast hl),Nat.cast_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
