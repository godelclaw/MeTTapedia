import Mettapedia.Combinatorics.WitnessRigidity.Nonroots

/-!
# An oriented Hamming layer as the zero set

After a common rescaling, the check is a count of selected, possibly
inverted bits minus one integer level. Equality is interpreted in the
field, so the level may initially be a residue class.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

open scoped symmDiff

structure Layer (ι : Type*) where
  active : Finset ι
  inverted : Finset ι
  sub : inverted ⊆ active
  level : ℕ
  le : level ≤ active.card

def Layer.count (L : Layer ι) (z : Finset ι) := ((z ∆ L.inverted) ∩ L.active).card

def Layer.score (L : Layer ι) (K : Type*) [Field K] (z : Finset ι) : K :=
  (L.count z : K) - L.level

variable {L : Layer ι}

theorem Layer.count_le (L : Layer ι) (z : Finset ι) : L.count z ≤ L.active.card :=
  card_le_card inter_subset_right

theorem Layer.count_eq (L : Layer ι) (z : Finset ι) :
    L.count z = (z ∩ (L.active \ L.inverted)).card + (L.inverted \ z).card := by
  have he : (z ∆ L.inverted) ∩ L.active =
      z ∩ (L.active \ L.inverted) ∪ (L.inverted \ z) := by
    ext j
    simp only [mem_inter,mem_symmDiff,mem_union,mem_sdiff]
    have := fun h : j ∈ L.inverted => L.sub h
    tauto
  have hd : Disjoint (z ∩ (L.active \ L.inverted)) (L.inverted \ z) := by
    exact disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp hk).2 (mem_inter.mp hj).1
  rw [count,he,card_union_of_disjoint hd]

def Layer.coeff (L : Layer ι) (K : Type*) [Field K] (j : ι) : K :=
  (if j ∈ L.active \ L.inverted then 1 else 0) - (if j ∈ L.inverted then 1 else 0)

omit [DecidableEq K] in
theorem Layer.score_eq (L : Layer ι) (K : Type*) [Field K] (z : Finset ι) :
    L.score K z = ((L.inverted.card:K) - L.level) + ∑ j ∈ z, L.coeff K j := by
  unfold score coeff
  rw [L.count_eq,card_sdiff,Nat.cast_add,Nat.cast_sub (card_le_card inter_subset_right),
    sum_sub_distrib,sum_ite_mem _ _ (fun _ => (1:K)),sum_ite_mem _ _ (fun _ => (1:K))]
  simp
  ring

theorem Layer.linear (L : Layer ι) (K : Type*) [Field K] :
    LinearForm (L.score K) := ⟨_,_,L.score_eq K⟩

omit [DecidableEq ι] in
theorem Band.root (b : Band S g) : ∃ z ⊆ S, g z = 0 := by
  by_contra! h
  have hh : nonroots S g = 2^S.card := by
    unfold nonroots
    rw [filter_true_of_mem (fun z hz => h z (mem_powerset.mp hz)),card_powerset]
  have := b.hi
  omega

theorem Band.layer (b : Band S g) (hi : i ∈ S) (hc : slope g i ≠ 0) :
    ∃ L : Layer ι, L.active = directions S g ∧
      ∀ z ⊆ S, g z = slope g i * L.score K z := by
  obtain ⟨r,hr,he⟩ := b.root
  let T := directions S g
  let N := T.filter fun j => slope g j = -slope g i
  let L : Layer ι := ⟨T,N,filter_subset _ _,((r ∆ N) ∩ T).card,
    card_le_card inter_subset_right⟩
  have hc' (j) (hj : j ∈ S) : slope g j = slope g i * L.coeff K j := by
    have hm : j ∈ T ↔ slope g j ≠ 0 := by simp [T,directions,hj]
    by_cases h : slope g j = 0
    · simp [Layer.coeff,L,N,hm,h]
    by_cases hn : slope g j = -slope g i
    · simp [Layer.coeff,L,N,hm,hn,hc]
    have ha := ((b.aligned hi hc hj).resolve_left h).resolve_right hn
    simpa [Layer.coeff,L,N,hm,h,hn] using ha
  have hd (z) (hz : z ⊆ S) :
      g z - slope g i * L.score K z = g ∅ - slope g i * (L.inverted.card - (L.level:K)) := by
    rw [b.linear.expand z,sum_congr rfl (fun j hj => hc' j (hz hj)),← mul_sum,L.score_eq]
    ring
  refine ⟨L,rfl,fun z hz => sub_eq_zero.mp ?_⟩
  rw [hd _ hz,← hd _ hr,he,Layer.score,show L.count r = L.level from rfl,sub_self,mul_zero,
    sub_zero]

omit [DecidableEq K] in
theorem Layer.ternary (L : Layer ι) (hp : (3:K) = 0) (z : Finset ι) :
    L.score K z = 0 ∨ L.score K z = 1 ∨ L.score K z = -1 := by
  have h (n : ℕ) : (n:K) = 0 ∨ (n:K) = 1 ∨ (n:K) = -1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      rcases ih with a|a|a
      · simp [a]
      · exact Or.inr (Or.inr (by linear_combination a + hp))
      · simp [a]
  have e : (1:K) - -1 = -1 := by linear_combination hp
  have e' : (-1:K) - 1 = 1 := by linear_combination -hp
  unfold score
  rcases h (L.count z) with a|a|a <;> rcases h L.level with b|b|b <;>
    rw [a,b] <;> first | exact .inr (.inr e) | exact .inr (.inl e') | simp

theorem Layer.root_count (L : Layer ι) (hs : L.active ⊆ S) (K : Type*) [Field K]
    [DecidableEq K] :
    2^(S.card - L.active.card) * Pascal.total (visits (1 - (L.level:K))) L.active.card 0 +
      nonroots S (L.score K) = 2^S.card := by
  let v := visits (1 - (L.level:K))
  have hm (z) (hz : z ∈ S.powerset) : z ∆ L.inverted ∈ S.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hz) (L.sub.trans hs)))
  have ht : (∑ z ∈ S.powerset, v (L.count z)) =
      ∑ z ∈ S.powerset, v (0+(z ∩ L.active).card) := by
    apply sum_bij' (fun z _ => z ∆ L.inverted) (fun z _ => z ∆ L.inverted) hm hm
    · exact fun z _ => symmDiff_symmDiff_cancel_right _ _
    · exact fun z _ => symmDiff_symmDiff_cancel_right _ _
    · intro z _
      rw [Nat.zero_add]; rfl
  have he (z) (_ : z ∈ S.powerset) :
      v (L.count z) + (if L.score K z ≠ 0 then 1 else 0 : ℕ) = 1 := by
    have q : 1 - (L.level:K) + (L.count z:K) = 1 ↔ L.score K z = 0 :=
      ⟨fun h => by unfold score; linear_combination h,
       fun h => by unfold score at h; linear_combination h⟩
    simp only [v,visits,q]
    split <;> simp_all
  rw [visits_sum,inter_eq_right.mpr hs] at ht
  change _ * Pascal.total v _ _ + _ = _
  rw [← ht,nonroots,card_filter,← sum_add_distrib,sum_const_nat he,card_powerset,mul_one]

end Mettapedia.Combinatorics.WitnessRigidity
