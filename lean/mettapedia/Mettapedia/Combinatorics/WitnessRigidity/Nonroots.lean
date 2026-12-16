import Mettapedia.Combinatorics.WitnessRigidity.Affine
import Mettapedia.Combinatorics.WitnessRigidity.Nonternary

/-!
# Affine functions nonzero on between half and three quarters of a cube

Expose one coordinate whose slope is nonzero. On each parallel edge
there is one root exactly when the predicted coordinate is a bit.
More than a quarter of the cube consists of roots, so these successful
predictions determine every other slope up to sign.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

def nonroots (S : Finset ι) (g : Finset ι → K) :=
  (S.powerset.filter fun z => g z ≠ 0).card

def directions (S : Finset ι) (g : Finset ι → K) :=
  S.filter fun i => slope g i ≠ 0

structure Band (S : Finset ι) (g : Finset ι → K) : Prop where
  linear : LinearForm g
  lo : 2^S.card < 2 * nonroots S g
  hi : 4 * nonroots S g < 3 * 2^S.card

omit [DecidableEq ι] in
theorem Band.direction (b : Band S g) : ∃ i ∈ S, slope g i ≠ 0 := by
  by_contra! h
  have he (z : Finset ι) (hz : z ⊆ S) : g z = g ∅ := by
    rw [b.linear.expand z,sum_eq_zero (fun j hj => h j (hz hj)),add_zero]
  by_cases hn : g ∅ = 0
  · have hh : nonroots S g = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z hz => not_not.mpr
        ((he z (mem_powerset.mp hz)).trans hn))
    have := b.lo
    rw [hh,mul_zero] at this
    exact (Nat.not_lt_zero _ this)
  · have hh : nonroots S g = 2^S.card := by
      unfold nonroots
      rw [filter_true_of_mem (fun z hz => by rw [he z (mem_powerset.mp hz)]; exact hn),
        card_powerset]
    have := b.hi
    omega

omit [DecidableEq K] [DecidableEq ι] in
theorem LinearForm.normalize (hg : LinearForm g) (c : K) (z : Finset ι) :
    -(g z) / c = -(g ∅) / c + ∑ j ∈ z, -(slope g j) / c := by
  rw [hg.expand z,neg_add,add_div]
  simp only [div_eq_mul_inv,← sum_mul,sum_neg_distrib]

theorem LinearForm.root_count (hg : LinearForm g) (hi : i ∉ Y) (hc : slope g i ≠ 0) :
    successes Y (fun z => -(g z) / slope g i) + nonroots (insert i Y) g =
      2 * 2^Y.card := by
  have he (z) (hz : z ∈ Y.powerset) :
      good (-(g z) / slope g i) + ((if g z ≠ 0 then 1 else 0 : ℕ) +
      (if g (insert i z) ≠ 0 then 1 else 0 : ℕ)) = 2 := by
    have eq : -(g z) / slope g i = 1 ↔ g z + slope g i = 0 := by
      rw [div_eq_iff hc,one_mul,neg_eq_iff_add_eq_zero]
    simp only [hg.step (notMem_mono (mem_powerset.mp hz) hi),good,eq,div_eq_zero_iff,
      or_iff_left hc,neg_eq_zero]
    by_cases h : g z = 0
    · simp [h,hc]
    by_cases h' : g z + slope g i = 0 <;> simp [h,h']
  unfold successes nonroots
  rw [card_filter,sum_powerset_insert hi,← sum_add_distrib,← sum_add_distrib,
    sum_const_nat he,card_powerset,mul_comm]

theorem Band.many (b : Band S g) (hi : i ∈ S) (hc : slope g i ≠ 0) :
    2^(S.erase i).card < 2 * successes (S.erase i) (fun z => -(g z) / slope g i) ∧
    successes (S.erase i) (fun z => -(g z) / slope g i) < 2^(S.erase i).card := by
  have he := b.linear.root_count (notMem_erase i S) hc
  rw [insert_erase hi] at he
  have hl := b.lo
  have hu := b.hi
  rw [← card_erase_add_one hi,pow_succ] at hl hu
  omega

theorem Band.aligned (b : Band S g) (hi : i ∈ S) (hc : slope g i ≠ 0) (hj : j ∈ S) :
    slope g j = 0 ∨ slope g j = slope g i ∨ slope g j = -slope g i := by
  by_cases hn : j = i
  · exact .inr (.inl (congrArg (slope g) hn))
  have hs := signed_slopes (g := fun z => -(g z)/slope g i)
    (b.linear.normalize _) (b.many hi hc).1 (mem_erase.mpr ⟨hn,hj⟩)
  rw [div_eq_zero_iff,or_iff_left hc,neg_eq_zero,div_eq_iff hc,div_eq_iff hc,
    one_mul,neg_one_mul,neg_inj,neg_eq_iff_eq_neg] at hs
  exact hs.imp_right Or.symm

theorem Band.directions_walk (b : Band S g) :
    ∃ (k : ℕ) (a : K), (directions S g).card = k+1 ∧
      2^k < 2 * walk a k ∧ walk a k < 2^k := by
  obtain ⟨i,hi,hc⟩ := b.direction
  let Y := S.erase i
  let c (j : ι) := -(slope g j) / slope g i
  let k := (Y.filter fun j => c j ≠ 0).card
  let u := fun z => -(g z) / slope g i
  obtain ⟨many,few⟩ := b.many hi hc
  have eq : ∀ z, u z = -(g ∅)/slope g i + ∑ j ∈ z, c j := b.linear.normalize _
  obtain ⟨t,ht⟩ := count_slopes c Y (fun _ hj => signed_slopes eq many hj)
  have he : successes Y u = 2^(Y.card-k) * walk (-(g ∅) / slope g i + t) k := by
    unfold successes
    simp_rw [eq]
    exact ht _
  have hx : (directions S g).card = k+1 := by
    have hd : Y.filter (fun j => c j ≠ 0) = (directions S g).erase i := by
      ext j; simp [c,hc,Y,directions,and_assoc]
    rw [show k = _ from congrArg Finset.card hd,
      card_erase_add_one (show i ∈ directions S g from mem_filter.mpr ⟨hi,hc⟩)]
  have hk : k ≤ Y.card := card_le_card (filter_subset _ _)
  have hp : 2^(Y.card-k)*2^k = 2^Y.card := by rw [← pow_add,Nat.sub_add_cancel hk]
  change 2^Y.card < 2 * successes Y u at many
  change successes Y u < 2^Y.card at few
  rw [he,← hp,mul_left_comm] at many
  rw [he,← hp] at few
  exact ⟨k,_,hx,Nat.lt_of_mul_lt_mul_left many,Nat.lt_of_mul_lt_mul_left few⟩

theorem Band.bounds (b : Band S g) :
    (2:K) ≠ 0 ∧ 3 ≤ (directions S g).card ∧
    ((3:K) ≠ 0 → (directions S g).card ≤ 8) := by
  obtain ⟨k,a,he,lo,hi⟩ := b.directions_walk
  refine ⟨?_,?_,?_⟩
  · intro hn
    rw [walk_two a hn] at lo hi
    have hp := Nat.two_pow_pos k
    unfold good at lo hi
    split at lo <;> simp_all
  · by_contra! h
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> norm_num at lo hi <;> omega
  · intro hc
    have := walk_class a hc lo hi
    unfold Pascal.Central at this
    omega

end Mettapedia.Combinatorics.WitnessRigidity
