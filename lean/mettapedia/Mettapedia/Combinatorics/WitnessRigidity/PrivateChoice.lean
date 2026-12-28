import Mettapedia.Combinatorics.WitnessRigidity.PrivateCover

/-!
# A finite covering estimate for regular families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section


variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem amplification (a b k : ℕ) :
    a^(k+1)+(k+1)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a+b) (k+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [pow_succ a (k+1),pow_succ a k]
    nlinarith only [Nat.zero_le ((k+1)*b*a^k*b)]

theorem half {n u m : ℕ} (hm : 0 < m) (hu : u ≤ n) (hn : n ≤ m*u) :
    2*(n-u)^m ≤ n^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hv := amplification (n-u) u k
  rw [Nat.sub_add_cancel hu] at hv
  have he : (n-u)^(k+1) ≤ (k+1)*u*(n-u)^k := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) hn)
  rw [two_mul]
  exact (Nat.add_le_add_left he _).trans hv

theorem cover {u m b : ℕ} (B : X → Finset Y)
    (hu : ∀ x, (B x).card = u) (hm : 0 < m) (hy : Fintype.card Y ≤ m*u)
    (hx : Fintype.card X ≤ 2^b) [Nonempty Y] :
    ∃ c : Fin (m*(b+1)) → Y, ∀ x, ∃ j, c j ∈ B x := by
  let k := m*(b+1)
  let N := Fintype.card Y
  let forbidden (x : X) := Fintype.piFinset
    (fun _ : Fin k => (univ : Finset Y) \ B x)
  have he (x : X) : (forbidden x).card = (N-u)^k := by
    simp only [forbidden,N,Fintype.card_piFinset,card_sdiff_of_subset (subset_univ _),
      prod_const,card_univ,Fintype.card_fin,hu]
  by_cases hn : Nonempty X
  · have hh := half hm (show u ≤ N by rw [← hu hn.some]; exact card_le_univ _) hy
    have hc : (univ.biUnion forbidden).card < (univ : Finset (Fin k → Y)).card := by
      refine lt_of_le_of_lt card_biUnion_le ?_
      simp only [he,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin]
      by_cases hz : (N-u)^k = 0
      · rw [hz,mul_zero]
        exact pow_pos Fintype.card_pos _
      have hb : Fintype.card X < 2^(b+1) :=
        hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pos_of_ne_zero hz)) ?_
      unfold k
      rw [pow_mul,pow_mul N m,← mul_pow]
      exact Nat.pow_le_pow_left hh _
    obtain ⟨c,_,hc'⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨c,fun x => ?_⟩
    by_contra! h
    exact hc' (mem_biUnion.mpr ⟨x,mem_univ _, Fintype.mem_piFinset.mpr fun i =>
      mem_sdiff.mpr ⟨mem_univ _,h i⟩⟩)
  · exact ⟨fun _ => Classical.arbitrary Y,fun x => (hn ⟨x⟩).elim⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
