import Mettapedia.Combinatorics.WitnessRigidity.Layer

/-!
# Affine functions vanishing on one Hamming layer

At every interior level, exchanges identify the slopes of an affine
function that vanishes on the whole layer. The affine part of the
vanishing ideal is spanned by the count minus the level over any
field, including when further levels have the same residue.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

open scoped symmDiff

variable {L : Layer ι} {T : Finset ι} {t : ℕ}

omit [DecidableEq K] in
theorem LinearForm.reflection (hg : LinearForm g) (N : Finset ι) :
    LinearForm (fun z => g (z ∆ N)) := by
  refine ⟨g N,fun j => if j ∈ N then -slope g j else slope g j,?_⟩
  intro z
  dsimp only
  induction z using Finset.induction_on with
  | empty => simp [Finset.symmDiff_def]
  | @insert i z hi ih =>
    rw [sum_insert hi]
    by_cases hn : i ∈ N
    · have h : insert i (insert i z ∆ N) = z ∆ N := by
        ext j
        by_cases e : j = i
        · simp [e,mem_symmDiff,hi,hn]
        · simp [mem_symmDiff,e]
      have hp := hg.step (by simp [mem_symmDiff,hn] : i ∉ (insert i z ∆ N))
      rw [h,ih] at hp
      rw [ite_eq_left hn]
      linear_combination -hp
    · have h : insert i z ∆ N = insert i (z ∆ N) := by
        ext j
        by_cases e : j = i
        · simp [e,mem_symmDiff,hn]
        · simp [mem_symmDiff,e]
      rw [h,hg.step (by simp [mem_symmDiff,hi,hn]),ih,ite_eq_right hn]
      ring

omit [DecidableEq K] in
theorem LinearForm.exchange (hg : LinearForm g) (ht : 0 < t) (hk : t < T.card)
    (hz : ∀ z ⊆ T, z.card = t → g z = 0)
    (hi : i ∈ T) (hj : j ∈ T) : slope g i = slope g j := by
  by_cases ne : i = j
  · rw [ne]
  have hj' := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have hc : t-1 ≤ ((T.erase i).erase j).card := by
    have := card_erase_add_one hi
    have := card_erase_add_one hj'
    omega
  obtain ⟨z,hs,he⟩ := exists_subset_card_eq hc
  obtain ⟨hs,nj⟩ := subset_erase.mp hs
  obtain ⟨hs,ni⟩ := subset_erase.mp hs
  have ha := hz _ (insert_subset_iff.mpr ⟨hi,hs⟩) (by rw [card_insert_of_notMem ni]; omega)
  have hb := hz _ (insert_subset_iff.mpr ⟨hj,hs⟩) (by rw [card_insert_of_notMem nj]; omega)
  rw [hg.step ni] at ha
  rw [hg.step nj] at hb
  exact add_left_cancel (ha.trans hb.symm)

omit [DecidableEq K] in
theorem LinearForm.slice (hg : LinearForm g) (hs : T ⊆ S)
    (ht : 0 < t) (hk : t < T.card)
    (hz : ∀ z ⊆ S, (z ∩ T).card = t → g z = 0) :
    ∃ c : K, ∀ z ⊆ S, g z = c * (((z ∩ T).card:K) - t) := by
  obtain ⟨i,hi⟩ := card_pos.mp (ht.trans hk)
  obtain ⟨r,hr,he⟩ := exists_subset_card_eq hk.le
  have hh (z) (hz' : z ⊆ T) (e : z.card = t) : g z = 0 :=
    hz z (hz'.trans hs) (by rw [inter_eq_left.mpr hz',e])
  have hd (j) (hj : j ∈ S) : slope g j = if j ∈ T then slope g i else 0 := by
    by_cases h : j ∈ T
    · exact (hg.exchange ht hk hh h hi).trans (ite_eq_left h).symm
    rw [ite_eq_right h]
    have ha := hz _ (insert_subset_iff.mpr ⟨hj,hr.trans hs⟩)
      (by rw [insert_inter_of_notMem h,inter_eq_left.mpr hr,he])
    rwa [hg.step (notMem_mono hr h),hh r hr he,zero_add] at ha
  have eq (z) (h : z ⊆ S) : g z = g ∅ + ((z ∩ T).card:K)*slope g i := by
    rw [hg.expand z,sum_congr rfl (fun j hj => hd j (h hj)),
      sum_ite_mem _ _ (fun _ => slope g i),sum_const,nsmul_eq_mul]
  have h₀ := eq r (hr.trans hs)
  rw [inter_eq_left.mpr hr,he,hh r hr he] at h₀
  refine ⟨slope g i,fun z hz' => ?_⟩
  rw [eq z hz']
  linear_combination -h₀

omit [DecidableEq K] in
theorem Layer.ideal (L : Layer ι) (hg : LinearForm g) (hs : L.active ⊆ S)
    (ht : 0 < L.level) (hk : L.level < L.active.card)
    (hz : ∀ z ⊆ S, L.count z = L.level → g z = 0) :
    ∃ c : K, ∀ z ⊆ S, g z = c * L.score K z := by
  have hh (z) (h : z ⊆ S) : z ∆ L.inverted ⊆ S :=
    symmDiff_subset_union.trans (union_subset h (L.sub.trans hs))
  obtain ⟨c,he⟩ := (hg.reflection L.inverted).slice hs ht hk (fun z h e =>
    hz _ (hh z h) (by rw [count,symmDiff_symmDiff_cancel_right]; exact e))
  refine ⟨c,fun z h => ?_⟩
  have := he _ (hh z h)
  rw [symmDiff_symmDiff_cancel_right] at this
  exact this

/-- The selected level has no other representative between zero and
the number of relevant coordinates. -/
def Layer.Unique (L : Layer ι) (K : Type*) [Field K] : Prop :=
  ∀ t ≤ L.active.card, (t:K) = L.level → t = L.level

omit [DecidableEq K] [DecidableEq ι] in
theorem Layer.unique_iff (L : Layer ι) (K : Type*) [Field K] :
    L.Unique K ↔ ∀ p : ℕ, 0 < p → (p:K) = 0 →
      L.level < p ∧ L.active.card - L.level < p := by
  constructor
  · intro h p hp he
    constructor
    · by_contra! hle
      have := h (L.level-p) (by have := L.le; omega) (by rw [Nat.cast_sub hle,he,sub_zero])
      omega
    · by_contra! hle
      have := h (L.level+p) (by omega) (by rw [Nat.cast_add,he,add_zero])
      omega
  · intro h t ht he
    rcases lt_trichotomy t L.level with e|e|e
    · have h₀ := (h (L.level-t) (by omega) (by rw [Nat.cast_sub e.le,he,sub_self])).1
      omega
    · exact e
    · have h₀ := (h (t-L.level) (by omega) (by rw [Nat.cast_sub e.le,he,sub_self])).2
      omega

omit [DecidableEq K] in
theorem Layer.Unique.zero (h : L.Unique K) (z : Finset ι) :
    L.score K z = 0 ↔ L.count z = L.level := by
  rw [score,sub_eq_zero]
  exact ⟨h _ (L.count_le _),fun e => by rw [e]⟩

omit [DecidableEq K] in
theorem Layer.full (L : Layer ι) (hs : L.active ⊆ S) (ht : t ≤ L.active.card) :
    ∃ z ⊆ S, L.count z = t := by
  obtain ⟨z,hz,hk⟩ := exists_subset_card_eq ht
  exact ⟨z ∆ L.inverted,symmDiff_subset_union.trans (union_subset hz L.sub |>.trans hs),
    by rw [count,symmDiff_symmDiff_cancel_right,inter_eq_left.mpr hz,hk]⟩

omit [DecidableEq K] in
theorem Layer.affine_iff (L : Layer ι) (hs : L.active ⊆ S) (ht : 0 < L.level)
    (hk : L.level < L.active.card) (K : Type*) [Field K] :
    (∃ h : Finset ι → K, LinearForm h ∧ ∀ z ⊆ S, h z = 0 ↔ L.count z = L.level) ↔
      L.Unique K := by
  constructor
  · rintro ⟨h,hh,he⟩ t hle hcast
    obtain ⟨c,hc⟩ := L.ideal hh hs ht hk (fun z hz => (he z hz).mpr)
    obtain ⟨z,hz,eq⟩ := L.full hs hle
    rw [← eq,← he z hz,hc _ hz,score,eq,hcast,sub_self,mul_zero]
  · exact fun hu => ⟨_,L.linear K,fun z _ => hu.zero z⟩

end Mettapedia.Combinatorics.WitnessRigidity
