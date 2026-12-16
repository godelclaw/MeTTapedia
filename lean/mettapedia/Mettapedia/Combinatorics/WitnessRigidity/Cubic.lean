import Mettapedia.Combinatorics.WitnessRigidity.Nonroots

/-!
# Third differences of affine Boolean reads

If an affine h takes values in {0,1} wherever an affine g is
nonzero, then the product g h (h − 1) vanishes on the whole cube.
Its third differences have only three terms, one for each choice of
the direction acting on g.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

structure BitOn (S : Finset ι) (g h : Finset ι → K) : Prop where
  linear : LinearForm h
  bit : ∀ z ⊆ S, g z ≠ 0 → h z = 0 ∨ h z = 1

omit [DecidableEq ι] in
theorem BitOn.enough (r : BitOn S g h) (lo : 2^S.card < 2 * nonroots S g) :
    2^S.card < 2 * successes S h := by
  apply lt_of_lt_of_le lo
  apply Nat.mul_le_mul_left
  rw [nonroots,card_filter,successes]
  refine sum_le_sum (fun z hz => ?_)
  by_cases hn : g z ≠ 0
  · rw [ite_eq_left hn,good,ite_eq_left (r.bit z (mem_powerset.mp hz) hn)]
  · rw [ite_eq_right hn]
    exact Nat.zero_le _

theorem BitOn.unit (r : BitOn S g h) (lo : 2^S.card < 2 * nonroots S g)
    (hi : i ∈ S) (hn : slope h i ≠ 0) : slope h i = 1 ∨ slope h i = -1 :=
  (signed_slopes r.linear.expand (r.enough lo) hi).resolve_left hn

omit [DecidableEq K] [DecidableEq ι] in
theorem BitOn.product (r : BitOn S g h) (hz : z ⊆ S) :
    g z * h z * (h z - 1) = 0 := by
  by_cases hn : g z = 0
  · simp [hn]
  rcases r.bit z hz hn with e|e <;> simp [e]

private def diff₂ (x y a b u v : K) :=
  2*x*u*v + a*v*(2*y+2*u+v-1) + b*u*(2*y+2*v+u-1)

omit [DecidableEq K] in
private theorem second (r : BitOn S g h) (hg : LinearForm g)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (hz : z ⊆ S) (ni : i ∉ z) (nj : j ∉ z) :
    diff₂ (g z) (h z) (slope g i) (slope g j) (slope h i) (slope h j) = 0 := by
  have a := r.product hz
  have b := r.product (insert_subset_iff.mpr ⟨hi,hz⟩)
  have c := r.product (insert_subset_iff.mpr ⟨hj,hz⟩)
  have d := r.product (insert_subset_iff.mpr ⟨hi,insert_subset_iff.mpr ⟨hj,hz⟩⟩)
  have nij : i ∉ insert j z := by simp [ne,ni]
  rw [hg.step nij,r.linear.step nij,hg.step nj,r.linear.step nj] at d
  rw [hg.step ni,r.linear.step ni] at b
  rw [hg.step nj,r.linear.step nj] at c
  unfold diff₂
  linear_combination d - b - c + a

omit [DecidableEq K] in
theorem BitOn.third (r : BitOn S g h) (hg : LinearForm g) (ht : (2:K) ≠ 0)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    slope g i * slope h j * slope h k + slope g j * slope h i * slope h k +
      slope g k * slope h i * slope h j = 0 := by
  have a := second r hg hi hj ij (empty_subset _) (notMem_empty _) (notMem_empty _)
  have b := second r hg hi hj ij (singleton_subset_iff.mpr hk)
    (by simp [ik]) (by simp [jk])
  have e : ({k} : Finset ι) = insert k ∅ := rfl
  rw [e,hg.step (notMem_empty _),r.linear.step (notMem_empty _)] at b
  apply mul_left_cancel₀ ht
  unfold diff₂ at a b
  linear_combination b - a

omit [DecidableEq K] in
theorem BitOn.includes (r : BitOn S g h) (hg : LinearForm g) (ht : (2:K) ≠ 0)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (bi : slope h i ≠ 0) (bj : slope h j ≠ 0)
    (hk : k ∈ S) (ck : slope g k ≠ 0) : slope h k ≠ 0 := by
  by_cases ik : i = k
  · exact ik ▸ bi
  by_cases jk : j = k
  · exact jk ▸ bj
  intro hz
  have he := r.third hg ht hi hj hk ij ik jk
  rw [hz,mul_zero,mul_zero,zero_add,zero_add] at he
  exact mul_ne_zero (mul_ne_zero ck bi) bj he

omit [DecidableEq ι] [DecidableEq K] in
private theorem signs {a b u v : K}
    (h : b = a ∨ b = -a) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    b*u = a*v ∨ b*u = -(a*v) := by
  rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp

omit [DecidableEq ι] [DecidableEq K] in
private theorem triple {a b c u v w : K} (ha : a ≠ 0)
    (hb : b = a ∨ b = -a) (hc : c = a ∨ c = -a)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hw : w = 1 ∨ w = -1)
    (he : a*v*w + b*u*w + c*u*v = 0) : (3:K) = 0 ∧ b*u = a*v := by
  have hn : a*v*w ≠ 0 := by
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> simp [ha]
  rcases signs hb hu hv with e|e <;> rcases signs hc hu hw with f|f
  · refine ⟨?_,e⟩
    apply mul_right_cancel₀ hn
    rw [e,f,mul_right_comm a w v] at he
    linear_combination he
  all_goals
    rw [e,f] at he
    exfalso
    apply hn
  · linear_combination he
  · linear_combination he
  · linear_combination -he

omit [DecidableEq K] in
theorem BitOn.proportional (r : BitOn S g h) (hg : LinearForm g) (ht : (2:K) ≠ 0)
    (hp : (3:K) = 0) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (bj : slope h j ≠ 0)
    (he : slope g j * slope h i = slope g i * slope h j) (hk : k ∈ S) :
    slope g k * slope h i = slope g i * slope h k := by
  by_cases ik : i = k
  · rw [ik]
  by_cases jk : j = k
  · rwa [← jk]
  have e := r.third hg ht hi hj hk ij ik jk
  apply mul_right_cancel₀ bj
  linear_combination e - slope h k * he - slope g i * slope h j * slope h k * hp

omit [DecidableEq K] in
private theorem offset (r : BitOn S g h) (hg : LinearForm g)
    (ht : (2:K) ≠ 0) (hp : (3:K) = 0)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (bj : slope h j ≠ 0)
    (he : slope g j * slope h i = slope g i * slope h j) :
    g ∅ * slope h i = slope g i * (h ∅ + 1) := by
  have a := second r hg hi hj ij (empty_subset _) (notMem_empty _) (notMem_empty _)
  unfold diff₂ at a
  apply mul_left_cancel₀ (mul_ne_zero ht bj)
  linear_combination a - (2*h ∅ + 2*slope h j + slope h i - 1) * he -
    slope g i * slope h j * (2*h ∅ + slope h i + slope h j) * hp

/-- Any read depending on two or more directions is the same normalized
affine check up to inversion. This also holds over extension fields. -/
theorem BitOn.exceptional (r : BitOn S g h) (b : Band S g)
    (many : 1 < (directions S h).card) (hi : i ∈ S) (ci : slope g i ≠ 0) :
    (3:K) = 0 ∧ ((∀ z ⊆ S, h z = g z / slope g i - 1) ∨
      (∀ z ⊆ S, h z = -(g z) / slope g i - 1)) := by
  obtain ⟨ht,hc,_⟩ := b.bounds
  have he : 1 < ((directions S g).erase i).card := by
    have := card_erase_add_one (show i ∈ directions S g from mem_filter.mpr ⟨hi,ci⟩)
    omega
  obtain ⟨j,k,hj,hk,jk⟩ := one_lt_card_iff.mp he
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  obtain ⟨hj,cj⟩ := mem_filter.mp hj
  obtain ⟨hk,ck⟩ := mem_filter.mp hk
  obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp many
  obtain ⟨hu,bu⟩ := mem_filter.mp hu
  obtain ⟨hv,bv⟩ := mem_filter.mp hv
  have active := fun l => r.includes (k := l) b.linear ht hu hv uv bu bv
  have si := r.unit b.lo hi (active _ hi ci)
  have bj := active _ hj cj
  obtain ⟨hp,eq⟩ := triple ci ((b.aligned hi ci hj).resolve_left cj)
    ((b.aligned hi ci hk).resolve_left ck) si (r.unit b.lo hj bj)
    (r.unit b.lo hk (active _ hk ck)) (r.third b.linear ht hi hj hk ji.symm ki.symm jk)
  have base := offset r b.linear ht hp hi hj ji.symm bj eq
  have he (z) (hz : z ⊆ S) : g z * slope h i = slope g i * (h z + 1) := by
    rw [b.linear.expand z,r.linear.expand z,add_mul,base,sum_mul]
    rw [sum_congr rfl (fun l hl =>
      r.proportional b.linear ht hp hi hj ji.symm bj eq (hz hl)),← mul_sum]
    ring
  refine ⟨hp,?_⟩
  rcases si with e|e
  · left; intro z hz
    rw [eq_sub_iff_add_eq,eq_div_iff ci,mul_comm,← he _ hz,e,mul_one]
  · right; intro z hz
    rw [eq_sub_iff_add_eq,eq_div_iff ci,mul_comm,← he _ hz,e,mul_neg_one]

end Mettapedia.Combinatorics.WitnessRigidity
