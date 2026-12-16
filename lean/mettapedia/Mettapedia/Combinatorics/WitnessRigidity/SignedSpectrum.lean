import Mettapedia.Combinatorics.WitnessRigidity.Predictions

/-!
# The exact open-interval spectrum over every field

The possible support sizes reduce to those of a single affine
polynomial on an active cube, with unused bits and pins. This is a
two-way statement for every ambient size and positive degree bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {m d n k w : ℕ} {S T : Finset ι}

/-- The nonroots of a Hamming-weight affine polynomial with free bits. -/
def WalkWeight (K : Type*) [Field K] [DecidableEq K] (m w : ℕ) : Prop :=
  ∃ (k : ℕ) (a : K), k ≤ m ∧ 2^(m-k) * walk a k + w = 2 * 2^m

theorem Vanishes.walk_weight (h : Vanishes f m) (lo : 2^m < weight f)
    (hi : 2*weight f < 3*2^m) : WalkWeight K m (weight f) := by
  obtain ⟨Y,p,rfl⟩ := h.small_pivot ((Nat.two_pow_pos _).trans lo) hi
  obtain ⟨i,hi'⟩ := exists_residual lo
  have he := p.successes_count hi'
  obtain ⟨k,a,hk,ha⟩ := (p.predict_linear i).walk_count
    (by omega : 2^Y.card < 2*successes Y (predict f Y i))
  exact ⟨k,a,hk,ha ▸ he⟩

omit [Fintype ι] in
theorem visits_sum (a : K) (S T : Finset ι) (t : ℕ) :
    (∑ z ∈ S.powerset, visits a (t+(z ∩ T).card)) =
    2^(S.card - (S ∩ T).card) * Pascal.total (visits a) (S ∩ T).card t := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp [Pascal.total]
  | @insert i S hn ih =>
    rw [sum_powerset_insert hn,ih,card_insert_of_notMem hn]
    by_cases hi : i ∈ T
    · have hnot : i ∉ S ∩ T := fun h => hn (mem_inter.mp h).1
      have e (z) (hz : z ∈ S.powerset) :
          visits a (t + ((insert i z) ∩ T).card) = visits a (t+1+(z ∩ T).card) := by
        have hnz : i ∉ z ∩ T := notMem_mono (inter_subset_left.trans (mem_powerset.mp hz)) hn
        rw [insert_inter_of_mem hi,card_insert_of_notMem hnz,show t + ((z ∩ T).card+1) =
          t+1+(z ∩ T).card by omega]
      rw [sum_congr rfl e,ih,insert_inter_of_mem hi,card_insert_of_notMem hnot,
        Nat.add_sub_add_right,Pascal.total,mul_add]
    · simp only [insert_inter_of_notMem hi]
      rw [ih,Nat.succ_sub (card_le_card inter_subset_left),pow_succ]
      ring

def hamming (a : K) (T : Finset ι) (x : Finset ι) := a + ((x ∩ T).card : K) - 1

omit [Fintype ι] [DecidableEq K] in
theorem hamming_linear (a : K) (T : Finset ι) : LinearForm (hamming a T) := by
  refine ⟨a-1,fun j => if j ∈ T then 1 else 0,?_⟩
  intro x
  rw [sum_ite_mem x T (fun _ => (1:K))]
  simp [hamming]
  ring

theorem hamming_count (a : K) (hs : S.card = m+1) (ht : T ⊆ S) (hk : T.card = k+1) :
    2^(m-k)*walk a k + weight (alternatingOn S (hamming a T)) = 2*2^m := by
  have h := visits_sum a S T 0
  rw [inter_eq_right.mpr ht,hs,hk,Nat.add_sub_add_right] at h
  have e : (univ.filter fun z => alternatingOn S (hamming a T) z ≠ 0) =
      S.powerset.filter fun z => hamming a T z ≠ 0 := by ext; simp [alternatingOn_ne]
  rw [walk,← h,weight,e,card_filter,← sum_add_distrib]
  have he (z) (_ : z ∈ S.powerset) :
      visits a (0+(z ∩ T).card) + (if hamming a T z ≠ 0 then 1 else 0 : ℕ) = 1 := by
    simp only [visits,zero_add,hamming,ne_eq,sub_eq_zero]
    split <;> simp_all
  rw [sum_const_nat he,card_powerset,hs,pow_succ,mul_one,mul_comm]

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
theorem twist_twice (f : Finset ι → K) : twist (twist f) = f := by
  funext x
  rw [twist,twist,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

/-- Support spectrum in the strict interval for a fixed number of
coordinates. The characteristic controls the return times of the walk. -/
theorem signed_spectrum (K : Type*) [Field K] [DecidableEq K] (hn : Fintype.card ι = d+m)
    (hd : 0 < d) (lo : 2^m < w) (hi : 2*w < 3*2^m) :
    (∃ f : Finset ι → K, DegreeLE f d ∧ weight f = w) ↔ WalkWeight K m w := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [degree_iff,hn,Nat.add_sub_cancel_left] at hf
    rw [← weight_twist f] at lo hi ⊢
    exact hf.walk_weight lo hi
  · rintro ⟨k,a,hk,he⟩
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq
      (show m+1 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
    obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show k+1 ≤ S.card by omega)
    refine ⟨twist (alternatingOn S (hamming a T)),?_,?_⟩
    · rw [degree_iff,twist_twice,hn,Nat.add_sub_cancel_left]
      simpa only [hs,Nat.add_sub_cancel] using alternatingOn_order (hamming_linear a T) S
    · rw [weight_twist]
      exact Nat.add_left_cancel ((hamming_count a hs ht hT).trans he.symm)

end Mettapedia.Combinatorics.WitnessRigidity
