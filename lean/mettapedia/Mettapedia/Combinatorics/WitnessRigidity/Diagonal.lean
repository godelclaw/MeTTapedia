import Mettapedia.Combinatorics.WitnessRigidity.PivotData

/-!
# Finding an informative row from single exchanges

For an active coordinate the diagonal covariance has weight below half
the pivot cube. Its order must therefore be exactly m−2. Testing it
there produces a nonzero response without querying any double exchange.
The formula reduces to twice a product of two single exchanges divided
by the pivot value.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

omit [DecidableEq K] in
theorem Pivot.diagonal (p : Pivot f Y) (hs : S.card + 2 = Y.card) (hu : S ⊆ Y)
    (i : ι) : response f Y (insert i S) i = -face (cov f Y i i) S ∅ := by
  have ht := card_insert_le i S
  unfold cov
  rw [p.response_eq (by omega), face_project, inter_eq_right.mpr hu, face_mul_bit,
    (p.residual_order i) S (by omega),zero_sub, neg_neg, entry]

theorem SmallPivot.detect (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    ∃ B ⊆ Y, B.card + 2 = Y.card ∧ response f Y (insert i B) i ≠ 0 := by
  have hn : ¬ Vanishes (cov f Y i i) (Y.card - 1) := by
    intro hv
    have := hv.minimum (p.variance_pos hi)
    have := pow_pred Y.card
    have := p.count hi
    have := p.small
    omega
  unfold Vanishes at hn
  push Not at hn
  obtain ⟨T,ht,hn⟩ := hn
  have hb : face (cov f Y i i) (Y ∩ T) ∅ ≠ 0 := by
    unfold cov at hn ⊢
    rwa [face_project,← inter_assoc, inter_self,← face_project]
  have hl : Y.card - 2 ≤ (Y ∩ T).card := le_of_not_gt fun h => hb (p.cov_order i i _ h)
  have := card_le_card (inter_subset_right (s₁ := Y) (s₂ := T))
  have he : (Y ∩ T).card + 2 = Y.card := by omega
  exact ⟨_,inter_subset_left,he, by rw [p.diagonal he inter_subset_left]; exact neg_ne_zero.mpr hb⟩

omit [DecidableEq K] in
theorem active_of_response (p : Pivot f Y) (hs : S.card < Y.card)
    (h : response f Y S i ≠ 0) : ∃ x, residual f Y i x ≠ 0 := by
  by_contra! hz
  exact h (by rw [p.response_eq hs]; simp [face,hz])

def probe (Y : Finset ι) (i a b : ι) := insert i ((Y.erase a).erase b)

omit [Fintype ι] in
theorem probe_lt {a b : ι} (ha : a ∈ Y) (hb : b ∈ Y)
    (hne : a ≠ b) (i : ι) : (probe Y i a b).card < Y.card := by
  have := card_erase_add_one ha
  have := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hne,hb⟩ : b ∈ Y.erase a)
  have := card_insert_le i ((Y.erase a).erase b)
  unfold probe
  omega

omit [DecidableEq K] in
theorem Pivot.pair_response (p : Pivot f Y) {a b : ι} (ha : a ∈ Y) (hb : b ∈ Y)
    (hne : a ≠ b) (i : ι) :
    response f Y (probe Y i a b) i =
      2 * entry f (Y.erase a) i * entry f (Y.erase b) i / face f Y ∅ := by
  let S := probe Y i a b
  have hs : S.card < Y.card := probe_lt ha hb hne i
  have hsub : ({a,b} : Finset ι) ⊆ Y := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  have h₀ (j) (hj : j ∈ Y) (hn : j ∉ ({a,b} : Finset ι)) :
      entry f S j * gradient f Y i j = 0 := by
    have hj' : j ∈ S := by
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact mem_insert_of_mem (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hj⟩⟩)
    rw [entry_of_mem p.lower hs hj', zero_mul]
  have e₁ : insert a S = insert i (Y.erase b) := by
    unfold S probe
    rw [insert_comm,erase_right_comm,insert_erase (mem_erase.mpr ⟨hne,ha⟩)]
  have e₂ : insert b S = insert i (Y.erase a) := by
    unfold S probe
    rw [insert_comm,insert_erase (mem_erase.mpr ⟨Ne.symm hne,hb⟩)]
  change (∑ j ∈ Y, entry f S j * gradient f Y i j) - entry f S i = _
  rw [← sum_subset hsub h₀, sum_pair hne,
    entry_of_mem p.lower hs (mem_insert_self i _), sub_zero,
    gradient,gradient,ite_eq_left ha,ite_eq_left hb]
  unfold entry
  rw [e₁,e₂]
  ring

theorem SmallPivot.active_iff (p : SmallPivot f Y) (i : ι) :
    0 < weight (residual f Y i) ↔
      ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧
        2 * entry f (Y.erase a) i * entry f (Y.erase b) i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨B,hb,hc,hn⟩ := p.detect hi
    have hs : (Y \ B).card = 2 := by rw [card_sdiff_of_subset hb]; omega
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hs
    have ha := mem_sdiff.mp (show a ∈ Y \ B by rw [he]; simp)
    have ht := mem_sdiff.mp (show b ∈ Y \ B by rw [he]; simp)
    have hu : (Y.erase a).erase b = B := by
      ext k
      constructor
      · intro h
        obtain ⟨hne,h⟩ := mem_erase.mp h
        obtain ⟨hn',hy⟩ := mem_erase.mp h
        by_contra h₀
        have h₁ := mem_sdiff.mpr ⟨hy,h₀⟩
        rw [he] at h₁
        simp [hne,hn'] at h₁
      · intro h
        exact mem_erase.mpr ⟨fun e => ht.2 (e ▸ h),
          mem_erase.mpr ⟨fun e => ha.2 (e ▸ h),hb h⟩⟩
    refine ⟨a,ha.1,b,ht.1,hab,?_⟩
    intro hz
    have e := p.pair_response ha.1 ht.1 hab i
    rw [probe,hu,hz,zero_div] at e
    exact hn e
  · rintro ⟨a,ha,b,hb,hne,h⟩
    apply weight_pos.mpr
    apply active_of_response p.toPivot (probe_lt ha hb hne i)
    rw [p.pair_response ha hb hne]
    exact div_ne_zero h p.detects

end Mettapedia.Combinatorics.WitnessRigidity
