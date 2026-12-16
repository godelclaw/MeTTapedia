import Mettapedia.Combinatorics.WitnessRigidity.TritScan

/-!
# Recovering a quadratic from a signed contraction

Reserve one new slot and orient it to agree with the retained slot on
the contraction. The correction belongs to the scanned linear family.
Padding with unused physical variables before adding the new slot
also handles contractions that cancel several incident edges.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}
variable {c m : ℕ} {book : List ℕ}
variable [Fintype ι] {z : F}

theorem vertex_pair (q : Quadratic f A) (hn : 0 < (vertices A).card) :
    ∃ i ∈ vertices A, ∃ j ∈ vertices A, i ≠ j ∧ A i j ≠ 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp hn
  obtain ⟨j,hj⟩ := mem_vertices.mp hi
  exact ⟨i,hi,j,mem_vertices.mpr ⟨i,by rwa [q.symm]⟩,fun h => hj (h ▸ q.diag _),hj⟩

/-- At four or more vertices preserve an edge outside the chosen pair.
This removes the expensive zero parent from the larger computations. -/
theorem keep_edge (q : Quadratic f A) (hn : 0 < (vertices A).card) :
    ∃ i ∈ vertices A, ∃ j ∈ vertices A, i ≠ j ∧
      ∀ e, (vertices (merge A i j e)).card ≠ 0 ∨ (vertices A).card ≤ 3 := by
  obtain ⟨u,hu,v,hv,uv,edge⟩ := vertex_pair q hn
  by_cases small : (vertices A).card ≤ 3
  · exact ⟨u,hu,v,hv,uv,fun _ => Or.inr small⟩
  have large : 1 < (outside A u v).card := by have := outside_size A u v; omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
  obtain ⟨hi,iu,iv⟩ := mem_outside.mp hi
  obtain ⟨hj,ju,jv⟩ := mem_outside.mp hj
  refine ⟨i,hi,j,hj,ne,fun e => Or.inl (ne_of_gt (card_pos.mpr ⟨u,mem_vertices.mpr ⟨v,?_⟩⟩))⟩
  rwa [merge_rest iu.symm ju.symm iv.symm jv.symm q.diag]

theorem merge_sub (hj : j ∈ vertices A) (ne : i ≠ j) (e : F) :
    vertices (merge A i j e) ⊆ (vertices A).erase i := by
  intro k hk
  rcases mem_insert.mp (merge_subset A i j e hk) with rfl|h
  · exact mem_erase.mpr ⟨ne.symm,hj⟩
  obtain ⟨ha,ki,_⟩ := mem_outside.mp h
  exact mem_erase.mpr ⟨ki,ha⟩

theorem row_sum (q : Quadratic f A) (hs : slots v n = (vertices A).erase i)
    (hd : Distinct v n) (x : Finset ι) :
    ∑ a ∈ range n, spin (v.col a) x * A i (v.col a) = linear (A i) x := by
  have inj : Set.InjOn v.col (range n : Finset ℕ) :=
    fun a ha b hb => hd a (mem_range.mp ha) b (mem_range.mp hb)
  rw [← sum_image (f := fun j => spin j x * A i j) inj]
  change ∑ j ∈ slots v n, spin j x * A i j = _
  rw [hs,linear]
  apply sum_subset (subset_univ _)
  intro k _ h
  have z : A i k = 0 := by
    by_cases ki : k = i
    · rw [ki,q.diag]
    by_contra hn
    exact h (mem_erase.mpr ⟨ki,mem_vertices.mpr ⟨i,by rwa [q.symm]⟩⟩)
  rw [z,mul_zero]

theorem correction (q : Quadratic f A) (he : e ≠ 0)
    (hs : slots v n = (vertices A).erase i) (hd : Distinct v n)
    (hb : b < n) (hj : v.col b = j) (z : F) :
    ∃ w : ℕ → F, ∀ x, (∑ a ∈ range n,
      stepValue (v.set n i (e * v.sgn b) (mul_ne_zero he (v.nz b))) n b a x * w a) =
      -(z * (spin i x - e * spin j x) * linear (A i) x) := by
  let δ := e * v.sgn b
  have δ₀ := mul_ne_zero he (v.nz b)
  refine ⟨fun a => -(z * δ * v.sgn a * A i (v.col a)),?_⟩
  intro x
  rw [← row_sum q hs hd,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have ha := mem_range.mp ha
  rw [stepValue,Frame.set_prev hb,Frame.set_prev ha]
  have en : (v.set n i (e*v.sgn b) δ₀).val x n = spin i x * δ := by
    simp [Frame.val,Frame.set,δ]
  have eb : v.val x b = spin j x * v.sgn b := by rw [Frame.val,hj]
  have eg : δ * (spin i x - e * spin j x) = spin i x * δ - spin j x * v.sgn b := by
    unfold δ
    linear_combination -(spin j x * v.sgn b) * sq he
  rw [en,eb,← eg,Frame.val]
  have ds : δ*δ = 1 := sq δ₀
  linear_combination -z * (spin i x - e * spin j x) * spin (v.col a) x * A i (v.col a) *
      (v.sgn a * v.sgn a) * ds -
    z * (spin i x - e * spin j x) * spin (v.col a) x * A i (v.col a) * sq (v.nz a)

theorem extension (q : Quadratic f A) (lf : Light f) (sz : (vertices A).card = n+1)
    (hi : i ∈ vertices A) (hj : j ∈ vertices A) (ne : i ≠ j) (he : e ≠ 0)
    (hn : n < 8) (hs : (vertices (merge A i j e)).card = m)
    (rep : Represents v m t z (contract f A i j e)) (rows : Rows n m t book) :
    Listed (n+1) book f := by
  have hm : m ≤ n := by have := merge_smaller hi hj e; omega
  have hv := (rep.covers (q.contracted ne e) hs).1
  have sz' : ((vertices A).erase i).card = n := by rw [card_erase_of_mem hi,sz]; omega
  obtain ⟨u,hr,hu⟩ := rep.pad (by rw [hv]; exact merge_sub hj ne e) (by rw [hv,hs]) sz' hm
  have du := (exact_slots (v := u) hu.symm.subset sz').2
  obtain ⟨b,hb,hj'⟩ := mem_slots.mp (show j ∈ slots u n by
    rw [hu]; exact mem_erase.mpr ⟨ne.symm,hj⟩)
  let y := u.set n i (e * u.sgn b) (mul_ne_zero he (u.nz b))
  have hy : slots y (n+1) = vertices A := by rw [Frame.slots_set,hu,insert_erase hi]
  have dy := (exact_slots (v := y) hy.symm.subset sz).2
  obtain ⟨w,hw⟩ := correction q he hu du hb hj' z
  obtain ⟨c,hc⟩ := rows b hb
  refine checkRow_sound hc hn hb hm rep.1 q dy hy lf w ?_
  intro x
  have r : Represents y m t z (contract f A i j e) :=
    hr.extend (fun _ hl _ => Frame.set_prev (hl.trans_le hm))
  rw [r.2,hw,contract]
  ring

theorem light_zero (q : Quadratic f A) (lf : Light f) (sz : (vertices A).card = 0) :
    ∀ x, f x = 0 := by
  have e : ∀ i x, f x - f (turn i x) = (0:F) - 0 := by
    intro i x
    have hi : i ∉ vertices A := by simp [card_eq_zero.mp sz]
    rw [q.inactive hi,sub_self,sub_self]
  obtain ⟨a,ha⟩ := turn_constant (g := fun _ => 0) e
  simp only [add_zero] at ha
  by_cases hz : a = 0
  · exact fun x => (ha x).trans hz
  have hw : weight f = 2^Fintype.card ι := by
    simp [weight,ha,hz,Fintype.card_finset]
  unfold Light at lf
  have := Nat.two_pow_pos (Fintype.card ι)
  omega

theorem covered [Nonempty ι] {lists : ℕ → List ℕ}
    (nil : 0 ∈ lists 0) (ok : ∀ n, 1 ≤ n → n < 8 → Level lists n)
    (q : Quadratic f A) (lf : Light f) (sz : (vertices A).card = n) (le : n ≤ 8) :
    Listed n (lists n) f := by
  induction n using Nat.strong_induction_on generalizing f A with
  | h n ih =>
    cases n with
    | zero =>
      let v : Frame ι := ⟨fun _ => Classical.arbitrary _,fun _ => 1,fun _ => one_ne_zero⟩
      refine ⟨0,nil,v,1,one_ne_zero,fun x => ?_⟩
      rw [light_zero q lf sz,one_mul]
      rfl
    | succ n =>
      have pos : 0 < (vertices A).card := by omega
      obtain ⟨i,hi,j,hj,ne,avoid⟩ := keep_edge q pos
      have lo : 1 ≤ n := by have := one_lt_card.mpr ⟨i,hi,j,hj,ne⟩; omega
      obtain ⟨e,he,ht⟩ := q.lighter i j
      have small := (merge_smaller hi hj e).trans_eq sz
      have lf' : Light (contract f A i j e) := le_trans (Nat.mul_le_mul_left 8 ht) lf
      obtain ⟨t,hb,v,z,rep⟩ := ih _ small (q.contracted ne e) lf' rfl (small.le.trans le)
      have rows := ok n lo le _ (Nat.le_of_lt_succ small)
        ((avoid e).imp_right (by omega)) t hb
      exact extension q lf sz hi hj ne he le rfl rep rows

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
