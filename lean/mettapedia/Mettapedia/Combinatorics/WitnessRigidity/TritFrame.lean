import Mettapedia.Combinatorics.WitnessRigidity.TritMask

/-!
# Reading independent signed coordinates

A frame assigns physical signs with arbitrary orientations to the
first n slots. Unused slots need no physical coordinates. Splitting
both cubes in turn proves the density formula even in an ambient
space much larger or smaller than the eight slots in the masks.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed



structure Frame (ι : Type*) where
  col : ℕ → ι
  sgn : ℕ → F
  nz : ∀ i, sgn i ≠ 0

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}

def Frame.val (v : Frame ι) (x : Finset ι) (i : ℕ) : F := spin (v.col i) x * v.sgn i

def Sees (v : Frame ι) (n k : ℕ) (x : Finset ι) : Prop :=
  ∀ i, i < n → signAt k i = v.val x i

def Reads (v : Frame ι) (n : ℕ) (p : Mask) (f : Finset ι → F) : Prop :=
  ∀ x k, k < 2^8 → Sees v n k x → At p k (f x)

def Distinct (v : Frame ι) (n : ℕ) : Prop :=
  ∀ a, a < n → ∀ b, b < n → v.col a = v.col b → a = b

theorem Frame.val_ne (v : Frame ι) (x : Finset ι) (i : ℕ) : v.val x i ≠ 0 :=
  mul_ne_zero (spin_ne _ _) (v.nz _)

theorem Frame.val_turn (v : Frame ι) (x : Finset ι) (i : ℕ) :
    v.val (turn (v.col i) x) i = -v.val x i := by
  rw [val,val,spin_turn,neg_mul]

theorem Frame.val_other (h : v.col a ≠ i) (x : Finset ι) :
    v.val (turn i x) a = v.val x a := by rw [Frame.val,Frame.val,spin_other h]

theorem signAt_low (hk : k < 2^r) : signAt k r = 1 := by
  simp [signAt,Nat.testBit_lt_two_pow hk]

theorem signAt_high (hk : k < 2^r) : signAt (2^r+k) r = -1 := by
  simp [signAt,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hk]

theorem signAt_keep (h : a < r) : signAt (2^r+k) a = signAt k a := by
  simp [signAt,Nat.testBit_two_pow_add_gt h]

theorem realize (v : Frame ι) (x : Finset ι) (r : ℕ) : ∃ k < 2^r, Sees v r k x := by
  induction r with
  | zero => exact ⟨0,by decide,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ r ih =>
    obtain ⟨k,hk,h⟩ := ih
    rw [pow_succ]
    rcases slope_sign _ _ (v.val_ne x r) one_ne_zero with e|e
    · refine ⟨k,by omega,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|u
      · exact (signAt_low hk).trans e.symm
      exact h _ u
    refine ⟨2^r+k,by omega,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|u
    · exact (signAt_high hk).trans e.symm
    exact (signAt_keep u).trans (h _ u)

theorem Sees.mono (h : Sees v n k x) (le : r ≤ n) : Sees v r k x :=
  fun i hi => h i (hi.trans_le le)

omit [DecidableEq ι] in
theorem Distinct.mono (h : Distinct v n) (le : r ≤ n) : Distinct v r :=
  fun i hi j hj => h i (hi.trans_le le) j (hj.trans_le le)

theorem Sees.high (h : Sees v n k x) (le : n ≤ r) : Sees v n (2^r+k) x :=
  fun i hi => (signAt_keep (hi.trans_le le)).trans (h i hi)

theorem Sees.turn_last (h : Sees v r k x) (d : Distinct v (r+1)) :
    Sees v r k (turn (v.col r) x) := by
  intro i hi
  rw [Frame.val_other (fun e => hi.ne (d i (by omega) r (by omega) e))]
  exact h _ hi

theorem Sees.last (h : Sees v r k x) (e : signAt k r = v.val x r) :
    Sees v (r+1) k x := by
  intro i hi
  rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|u
  · exact e
  exact h _ u

variable [Fintype ι]

theorem average (h : Distinct v n) (hn : n ≤ r)
    (u : ℕ → ℕ) (g : Finset ι → ℕ)
    (eq : ∀ x k, k < 2^r → Sees v n k x → u k = g x) :
    (∑ k ∈ range (2^r), u k) * 2^Fintype.card ι = (∑ x, g x) * 2^r := by
  induction r generalizing n u g with
  | zero =>
    have e : ∀ x, g x = u 0 := fun x => (eq x 0 (by decide)
      (fun i hi => (by omega : False).elim)).symm
    simp [e,Fintype.card_finset,mul_comm]
  | succ r ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
    by_cases small : n ≤ r
    · have h₁ := ih h small (fun k => u k + u (2^r+k)) (fun x => g x + g x)
        (fun x k hk hx => by
          simp only [eq x k (by rw [pow_succ]; omega) hx,
            eq x (2^r+k) (by rw [pow_succ]; omega) (hx.high small)])
      rw [h₁,sum_add_distrib]
      ring
    have e : n = r+1 := by omega
    subst n
    have h₁ : ∀ x k, k < 2^r → Sees v r k x →
        u k + u (2^r+k) = g x + g (turn (v.col r) x) := by
      intro x k hk hx
      have lo : k < 2^(r+1) := by rw [pow_succ]; omega
      have hi : 2^r+k < 2^(r+1) := by rw [pow_succ]; omega
      have ht := hx.turn_last h
      rcases slope_sign _ _ (v.val_ne x r) one_ne_zero with e|e
      · rw [eq x k lo (hx.last ((signAt_low hk).trans e.symm)),
          eq _ _ hi ((ht.high le_rfl).last (by rw [signAt_high hk,Frame.val_turn,e]))]
      rw [eq _ _ lo (ht.last (by rw [signAt_low hk,Frame.val_turn,e,neg_neg])),
        eq x _ hi ((hx.high le_rfl).last ((signAt_high hk).trans e.symm)),add_comm]
    rw [ih (h.mono (Nat.le_succ r)) le_rfl _ _ h₁,sum_add_distrib,sum_turn]
    ring

theorem Reads.weight (h : Reads v n p f) (d : Distinct v n) (hn : n ≤ 8) :
    p.score * 2^Fintype.card ι = WitnessRigidity.weight f * 256 := by
  rw [Mask.score_eq]
  have e := average d hn p.used (fun x => present (f x)) (fun x k hk hx => (h x k hk hx).used)
  rwa [present_sum] at e

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
