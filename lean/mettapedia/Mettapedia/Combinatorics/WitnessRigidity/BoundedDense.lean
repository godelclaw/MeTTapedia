import Mettapedia.Combinatorics.WitnessRigidity.BoundedSimultaneous

/-!
# Singleton tests for the dense described sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}

variable {X : Type*} [Fintype X] [Fintype Y]


theorem power_linear (z u k : ℕ) :
    z^k * (z + k*u) ≤ (z+u)^k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ z^k * ((z+k*u)*(z+u)) := by
        rw [mul_assoc]
        apply Nat.mul_le_mul_left
        rw [Nat.succ_mul]
        nlinarith only [Nat.zero_le (k*u*u)]
      _ ≤ _ := by
        rw [← mul_assoc,mul_right_comm ((z+u)^k)]
        exact Nat.mul_le_mul_right _ ih

theorem halve {k : ℕ} (hk : 0 < k) (hs : s ≤ M) (h : M ≤ k*s) :
    2 * (M-s)^k ≤ M^k := by
  by_cases hz : M-s = 0
  · simp [hz,zero_pow (ne_of_gt hk)]
  have he := power_linear (M-s) s k
  rw [Nat.sub_add_cancel hs] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  rw [mul_comm 2, mul_assoc]
  exact (Nat.mul_le_mul_left _ (by omega : 2*(M-s) ≤ M-s+k*s)).trans he

variable [Nonempty Y]

theorem dense_tests (hm : 0 < m) (hM : Fintype.card Y ≤ B*m)
    (A : X → Finset Y) (hx : Fintype.card X ≤ 2^a) :
    ∃ f : Fin (8*m*(a+1)) → Y, ∀ x, B < 8*(A x).card → ∃ j, f j ∈ A x := by
  let k := 8*m
  let W := Fin (k*(a+1)) → Y
  let bad (x : X) : Finset W := Fintype.piFinset (fun _ => (A x)ᶜ)
  let T := univ.filter (fun x => B < 8*(A x).card)
  have he (x) (h : x ∈ T) : (bad x).card * 2^(a+1) ≤ Fintype.card W := by
    have hh := Nat.mul_le_mul_right m (mem_filter.mp h).2.le
    have hr : Fintype.card Y ≤ k * (A x).card :=
      hM.trans (hh.trans_eq (by unfold k;ring))
    have hu := Nat.pow_le_pow_left (halve (by unfold k;omega) (card_le_univ _) hr) (a+1)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm] at hu
    simpa [bad,W,Fintype.card_piFinset,card_compl] using hu
  have hn := SkipHosts.union_bound T bad he
  have ht : T.card < 2^(a+1) := (card_le_univ T).trans_lt
    (hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  by_contra! h
  have hu : univ ⊆ T.biUnion bad := by
    intro w _
    obtain ⟨x,hx',hf⟩ := h w
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx'⟩,
      Fintype.mem_piFinset.mpr fun i => mem_compl.mpr (hf i)⟩
  have hc : Fintype.card W ≤ (T.biUnion bad).card := by simpa using card_le_card hu
  exact (Nat.mul_lt_mul_of_pos_right ht (Fintype.card_pos (α := W))).not_ge
    ((mul_comm _ _).le.trans ((Nat.mul_le_mul_right _ hc).trans hn))

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
