import Mettapedia.Combinatorics.WitnessRigidity.Compression

/-!
# Exactly which ternary supports occur over large characteristics?

Among realizable ternary supports strictly between one and three
halves of minimum, simultaneous realizability in characteristic zero
or at least five requires and suffices that the weight be five quarters
of minimum and that m+1 physical bits form a copy basis.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}
variable {E : Type*} [Field E] [DecidableEq E] {A : Finset (Finset ι)}

omit [Fintype ι] in
theorem Layer.ternary_roots (L : Layer ι) (hs : L.active ⊆ S) :
    (slice S L.active L.level).card + nonroots S (L.score F) = 2^S.card := by
  have he := L.root_count hs F
  have eq := visits_sum (1-(L.level:F)) S L.active 0
  rw [inter_eq_right.mpr hs] at eq
  rw [← eq] at he
  rw [← he,add_left_inj,slice,card_filter]
  apply sum_congr rfl
  intro z _
  have hx : 1 - (L.level:F) + ((z ∩ L.active).card:F) = 1 ↔
      ((z ∩ L.active).card:F) = L.level :=
    ⟨fun h => by linear_combination h,fun h => by linear_combination h⟩
  simp only [visits,Nat.zero_add,hx]

omit [Fintype ι] in
theorem Layer.second_center (L : Layer ι) (hs : L.active ⊆ S)
    (hw : 8 * nonroots S (L.score F) = 5 * 2^S.card) :
    L.Central ∧ L.active.card ≤ 4 := by
  let k := L.active.card
  let a := 2 - ((L.level:F) + (k:F))
  have hr := L.ternary_roots hs
  have hx : 8*(slice S L.active L.level).card = 3*2^S.card := by omega
  have e : (8:ℤ)*(slice S L.active L.level).card = 3*2^S.card := by exact_mod_cast hx
  have hf := slice_formula hs (L.level:F)
  have he : (2:ℤ)^k = 8 * ((-1)^k * contrast a) := by
    apply mul_left_cancel₀ (pow_ne_zero S.card (by decide : (2:ℤ) ≠ 0))
    dsimp only [k,a]
    linear_combination 8 * hf - 3 * (2:ℤ)^L.active.card * e
  have ha := congrArg Int.natAbs he
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_neg,
    Int.natAbs_one,one_pow,one_mul] at ha
  have hl := L.le
  unfold contrast at ha
  split at ha
  · rename_i h
    have hk : k = 4 := Nat.pow_right_injective (a := 2) (by decide) ha
    have t : L.level = 2 := by
      unfold a at h; rw [hk] at h
      change L.level ≤ k at hl
      rcases (show L.level = 0 ∨ L.level = 1 ∨ L.level = 2 ∨ L.level = 3 ∨ L.level = 4
        by omega) with z|z|z|z|z <;> first | exact z | (rw [z] at h; exfalso; revert h; decide)
    unfold Central
    unfold k at hk
    omega
  · rename_i h
    have hk : k = 3 := Nat.pow_right_injective (a := 2) (by decide) ha
    have t : L.level = 1 ∨ L.level = 2 := by
      unfold a at h; rw [hk] at h
      change L.level ≤ k at hl
      rcases (show L.level = 0 ∨ L.level = 1 ∨ L.level = 2 ∨ L.level = 3
        by omega) with z|z|z|z <;> first | omega | (rw [z] at h; exfalso; revert h; decide)
    unfold Central
    unfold k at hk
    omega

theorem CopyBasis.second_change (h : CopyBasis A S) (hn : Fintype.card ι = d+m)
    (hs : S.card = m+1) (a : Realizable F d A) (hw : 4*A.card = 5*2^m)
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) : Realizable K d A := by
  obtain ⟨g,hg,he⟩ := (h.affine_iff hn hs).mp a
  have hc : projection A S = S.powerset.filter fun z => g z ≠ 0 := by
    ext z; simp [he]
  have hw' : 8 * nonroots S g = 5 * 2^S.card := by
    have hh := h.card
    rw [hc] at hh
    rw [nonroots,hh,hs,pow_succ]; omega
  have b : Band S g := by
    have := Nat.two_pow_pos S.card
    exact ⟨hg,by omega,by omega⟩
  obtain ⟨i,hi,ci⟩ := b.direction
  obtain ⟨L,hl,eq⟩ := b.layer hi ci
  have sub : L.active ⊆ S := hl.symm ▸ filter_subset _ _
  have hx : nonroots S g = nonroots S (L.score F) := by
    unfold nonroots
    congr 1
    ext z
    by_cases hz : z ⊆ S
    · simp [eq z hz,hz,ci]
    · simp [hz]
  rw [hx] at hw'
  obtain ⟨c,le⟩ := L.second_center sub hw'
  have hu := c.ternary (by decide : (3:F) = 0) |>.mpr le
  apply (h.affine_iff hn hs).mpr
  refine ⟨_,L.linear K,fun z => ?_⟩
  rw [he z]
  by_cases hz : z ⊆ S
  · simp [hz,eq _ hz,ci,hu.zero,c.zero_iff h₂ h₃]
  · simp [hz]

theorem Realizable.large_iff (a : Realizable E d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m) (hp : (3:E) = 0)
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) :
    Realizable K d A ↔ 4*A.card = 5*2^m ∧ ∃ S, CopyBasis A S ∧ S.card = m+1 := by
  constructor
  · intro b
    exact ⟨(b.ternary_iff hn lo hi h₃ hp).mp a,b.basis hn lo hi h₃⟩
  · rintro ⟨hw,S,hs,hc⟩
    have h : Realizable F d A :=
      a.change hn lo hi (by decide) (iff_of_true hp (by decide))
    exact hs.second_change hn hc h hw h₂ h₃

end Mettapedia.Combinatorics.WitnessRigidity
