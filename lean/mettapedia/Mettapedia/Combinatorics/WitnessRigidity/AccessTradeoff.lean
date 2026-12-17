import Mettapedia.Combinatorics.WitnessRigidity.AccessWeights

/-!
# An explicit space and observation tradeoff

Here M is the input length, k bounds transcript information, and
2^s bounds the number of disjoint sets of compatible labels. When
5k + 15s ≤ 4M, a radius-n Hamming ball forces observation cost
strictly greater than n on some s+1 queries. The exact volume
inequality is available separately.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

variable {I C H Y K : Type*} [Field K] [Fintype I] [DecidableEq I] [DecidableEq C]
  [Fintype H] [DecidableEq Y] {V : Set (Finset I → K)}
  {target : I → Finset I → Y} {c : Finset I → C} {read : I → C → H → Y}
  {S : Set (Finset I)} {n a b s k : ℕ}

theorem volume_bound (I : Type*) [Fintype I] [DecidableEq I] (s d : ℕ) (pos : 0 < d) :
    d^Fintype.card I * volume I s ≤ (1+d)^Fintype.card I * d^s := by
  let B : Finset (Finset I) := {u : Finset I | #u ≤ s}
  let l (u : Finset I) := d ^ #(univ \ u)
  have gen : ∑ u, l u = (1+d)^Fintype.card I := by
    simpa [l] using (prod_add (fun _ : I => (1:ℕ)) (fun _ => d) univ).symm
  calc
    _ = ∑ _u ∈ B, d^Fintype.card I := by simp [Nat.mul_comm,volume,B]
    _ ≤ ∑ u ∈ B, l u * d^s := by
      refine sum_le_sum fun u hu => ?_
      unfold l
      rw [← pow_add,card_sdiff_of_subset (subset_univ _),card_univ]
      have h := (mem_filter.mp hu).2
      exact Nat.pow_le_pow_right pos (by omega)
    _ ≤ ∑ u, l u * d^s := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← sum_mul,gen]

theorem volume_small (pos : 0 < Fintype.card I) (short : 5*k+15*s ≤ 4*Fintype.card I) :
    2^k * volume I s < 2^Fintype.card I := by
  let M := Fintype.card I
  have v := volume_bound I s 8 (by decide)
  have fit : 2^(3*M)*(2^k * volume I s) ≤ 9^M * 2^(k+3*s) := by
    rw [pow_add,pow_mul,pow_mul,show (2:ℕ)^3 = 8 from rfl]
    convert Nat.mul_le_mul_left (2^k) v using 1 <;> ring
  have main : (9^M * 2^(k+3*s))^5 < (2^(3*M)*2^M)^5 := by
    calc
      _ = (9^5)^M * 2^((k+3*s)*5) := by rw [mul_pow,← pow_mul,Nat.mul_comm M,pow_mul,pow_mul]
      _ < (2^16)^M * 2^((k+3*s)*5) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) pos.ne') (Nat.two_pow_pos _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        unfold M
        omega
  by_contra! h
  exact main.not_ge (Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ h).trans fit) 5)

theorem Costs.tradeoff (p : Costs V target c read a b) (full : Complete V n S)
    (reveal : Reveals target) (pos : 0 < Fintype.card I)
    (range : #(univ.image c) ≤ 2^k) (short : 5*k+15*s ≤ 4*Fintype.card I)
    (few : ¬ Packs S (choices target c read univ) (2^(s+1))) :
    n < (s+1)*(a+b) := by
  by_contra! le
  exact (volume_small pos short).not_ge ((p.sauer full reveal few le).trans
    (Nat.mul_le_mul_right _ range))

theorem Costs.bits (p : Costs V target c read a b) (full : Complete V n S)
    (reveal : Reveals target) (pos : 0 < Fintype.card I)
    (range : #(univ.image c) ≤ 2^k) (short : 5*k+15*s ≤ 4*Fintype.card I)
    (labels : Fintype.card H ≤ 2^s) (ok : Answered target c read S) :
    n < (s+1)*(a+b) := by
  refine p.tradeoff full reveal pos range short (fun pack => ?_)
  have h := pack.abundant ok.abundant
  rw [mul_one] at h
  exact (Nat.pow_lt_pow_right (show 1 < 2 by decide) (Nat.lt_succ_self s)).not_ge
    (h.trans labels)

end Mettapedia.Combinatorics.WitnessRigidity.Access
