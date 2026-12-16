import Mettapedia.Combinatorics.WitnessRigidity.Blocks

/-!
# Sharp support spectrum at fixed size and row rank

Between minimum and three halves, the complete list of weights comes
from one Hamming residue check plus pins and free bits. This applies
both to arbitrary indicators of even degree and to full row rank systems.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {f : Finset ι → F} {U S : Finset J} {a : F} {n k r m d w : ℕ}

theorem modCheck_formula (k : ℕ) (a : F) :
    3 * (weight (modCheck k a) : ℤ) - 2^k =
      (-1:ℤ)^k * contrast (2 - (a + k)) := by
  have he := slice_formula (show (univ : Finset (Fin k)) ⊆ univ from Subset.rfl) a
  apply mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 from pow_ne_zero _ (by decide))
  rw [modCheck_weight]
  simpa only [slice,card_univ,Fintype.card_fin,powerset_univ,inter_univ] using he

theorem slice_as_check (hs : S ⊆ U) (a : F) :
    (slice U S a).card = weight (modCheck S.card a) * 2^(U.card-S.card) := by
  have e : (2:ℤ)^U.card = 2^S.card * 2^(U.card-S.card) := by
    rw [← pow_add,Nat.add_sub_of_le (card_le_card hs)]
  have he := slice_formula hs a
  rw [e,← modCheck_formula] at he
  have hc : ((slice U S a).card : ℤ) = weight (modCheck S.card a) * (2:ℤ)^(U.card-S.card) := by
    apply mul_left_cancel₀ (show 3 * (2:ℤ)^S.card ≠ 0 from by positivity)
    linear_combination he
  exact_mod_cast hc

/-- Only one Hamming residue count, with possible free bits, is needed. -/
def CheckWeight (m w : ℕ) : Prop :=
  ∃ (k : ℕ) (a : F), 4 ≤ k ∧ k ≤ m+2 ∧ w = weight (modCheck k a) * 2^(m+2-k)

theorem Indicator.check_weight (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m < weight f) (hi : 2 * weight f < 3 * 2^m) :
    CheckWeight m (weight f) := by
  obtain ⟨D,U,S,a,hu,hs,hk,he⟩ := (hf.thin_iff hn).mp ⟨hd,lo,hi⟩
  have := card_le_card hs
  refine ⟨S.card,a,by omega,by omega,?_⟩
  rw [he.card,slice_as_check hs,hu]

theorem RankWeight.thin_iff (hr : 0 < r) (lo : 2^m < w) (hi : 2*w < 3 * 2^m) :
    RankWeight (2*r+m) r w ↔ CheckWeight m w := by
  constructor
  · rintro ⟨I,K,hI,hK,A,B,hn,he,_,rfl⟩
    classical
    exact (system_indicator A B).check_weight (he.symm ▸ hn) (system_degree A B) lo hi
  · rintro ⟨k,a,hk,hle,rfl⟩
    exact RankWeight.pad_check hr (by omega) hle a

theorem RankWeight.second_gap (h : RankWeight (2*r+m) r w) :
    w = 0 ∨ w = 2^m ∨ 4*w = 5 * 2^m ∨ 21 * 2^m ≤ 16*w := by
  obtain ⟨I,K,hI,hK,A,B,hn,hr,_,rfl⟩ := h
  classical
  have he := (degree_iff.mp (system_degree A B)).second_gap
  rwa [hn,hr,Nat.add_sub_cancel_left,weight_twist] at he

theorem RankWeight.minimum (hr : r ≤ n) : RankWeight n r (2^(n-2*r)) := by
  rcases le_total n (2*r) with hn|hn
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero]
    exact compact hr hn
  · have h := (pairs r).mul (free (n-2*r))
    rwa [Nat.add_sub_of_le hn,add_zero,one_mul] at h

theorem RankWeight.minimum_le (h : RankWeight n r w) (hw : 0 < w) : 2^(n-2*r) ≤ w := by
  rcases le_total n (2*r) with hn|hn
  · rwa [Nat.sub_eq_zero_of_le hn,pow_zero]
  · have hh : RankWeight (2*r+(n-2*r)) r w := by rwa [Nat.add_sub_of_le hn]
    rcases hh.second_gap with h₀|h₀|h₀|h₀ <;> omega

/-- The ceiling handles the one- and two-solution minima as well. -/
def nextWeight (n r : ℕ) : ℕ := (5 * 2^(n-2*r) + 3) / 4

theorem RankWeight.second (hr : 0 < r) (hn : r < n) :
    RankWeight n r (nextWeight n r) := by
  unfold nextWeight
  rcases le_or_gt n (2*r) with h|h
  · have h₂ : RankWeight 2 1 2 := by
      have := RankWeight.check (by decide : 0 < 2) 1
      rw [modCheck_weight] at this
      convert this using 1
      decide
    rw [Nat.sub_eq_zero_of_le h,pow_zero]
    have he := h₂.mul (RankWeight.compact (r := r-1) (n := n-2) (by omega) (by omega))
    rw [show 2+(n-2) = n by omega,show 1+(r-1) = r by omega,mul_one] at he
    exact he
  · by_cases h₁ : n = 2*r+1
    · have he := RankWeight.pad_check hr (by decide : 0 < 3) (by decide : 3 ≤ 1+2) 1
      have hw : weight (modCheck 3 1) = 3 := by rw [modCheck_weight]; decide
      rw [h₁,Nat.add_sub_cancel_left]
      rwa [hw] at he
    · obtain ⟨u,hu⟩ : ∃ u, n = 2*r+(u+2) := ⟨n-2*r-2,by omega⟩
      have he := RankWeight.pad_check hr (by decide : 0 < 4) (by omega : 4 ≤ (u+2)+2) 0
      rw [second_attained,show u+2+2-4 = u by omega] at he
      rw [hu,Nat.add_sub_cancel_left,pow_add,show (2:ℕ)^2 = 4 from rfl,
        show (5*(2^u*4)+3)/4 = 5 * 2^u by omega]
      exact he

theorem RankWeight.next_le (h : RankWeight n r w) (hw : 2^(n-2*r) < w) :
    nextWeight n r ≤ w := by
  unfold nextWeight
  rcases le_total n (2*r) with hn|hn
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero] at *
    omega
  · have hh : RankWeight (2*r+(n-2*r)) r w := by rwa [Nat.add_sub_of_le hn]
    rcases hh.second_gap with h₀|h₀|h₀|h₀ <;> omega

/-- At every nondegenerate fixed pair of dimensions, the second positive
support is exactly the first integer at least five quarters of the minimum. -/
theorem first_two_weights (hr : 0 < r) (hn : r < n) :
    IsLeast {w | RankWeight n r w ∧ 0 < w} (2^(n-2*r)) ∧
    IsLeast {w | RankWeight n r w ∧ 2^(n-2*r) < w} (nextWeight n r) := by
  have := Nat.two_pow_pos (n-2*r)
  exact ⟨⟨⟨RankWeight.minimum hn.le,this⟩,fun _ h => h.1.minimum_le h.2⟩,
    ⟨⟨RankWeight.second hr hn,by unfold nextWeight; omega⟩,fun _ h => h.1.next_le h.2⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity
