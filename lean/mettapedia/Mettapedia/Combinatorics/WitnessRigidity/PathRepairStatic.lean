import Mettapedia.Combinatorics.WitnessRigidity.PathRepairDeadline

/-!
# Every individual request has an accurate response at the static radius
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def append (n : ℕ) (x : Clock) (a c : ℤ) := fun i =>
  if i = n+1 then a else if i = n+2 then c else x i

theorem pair_round {v c : ℤ} (hc : 0 ≤ c) (hu : c ≤ 4*v) :
    ∃ r s : ℤ, 0 ≤ r ∧ r ≤ v ∧ 0 ≤ s ∧ s ≤ 2*v ∧
      (s-2*r).natAbs + (c-2*s).natAbs ≤ 1 := by
  refine ⟨(c+1)/4,if c%4 = 2 then 2*((c+1)/4)+1 else 2*((c+1)/4),?_⟩
  split_ifs <;> omega

theorem extend (a c : ℤ) (x : Clock) (n : ℕ) :
    bill (n+2) (append n x a c) =
      bill n x + (a-2*x n).natAbs + (c-2*a).natAbs := by
  have he (j) (hj : j ≤ n) : append n x a c j = x j := by
    unfold append
    split_ifs <;> first | rfl | omega
  rw [bill_next,bill_next,congr_bill he,he n le_rfl]
  simp [append]

theorem fixed (k n : ℕ) (c : ℤ) (hc : 0 ≤ c) (hu : c ≤ full k n) :
    ∃ x : Clock, x n = c ∧ (∀ i ≤ n, 0 ≤ x i ∧ x i ≤ full k i) ∧
      bill n x ≤ radius n ∧ (∀ i < n, (drift x i).natAbs ≤ 1) := by
  match n with
  | 0 =>
    refine ⟨fun _ => c,rfl,?_,by rw [bill_zero]; omega,fun i hi => by omega⟩
    intro i hi
    rw [show i = 0 by omega]
    exact ⟨hc,hu⟩
  | 1 =>
    have he : full k 1 = 2*full k 0 := by simp [full,finish,mul_comm]
    let x := fun i : ℕ => if i = 0 then c/2 else c
    have hh : (x 1 - 2*x 0).natAbs ≤ 1 := by change (c-2*(c/2)).natAbs ≤ 1; omega
    refine ⟨x,rfl,?_,?_,?_⟩
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change 0 ≤ c/2 ∧ c/2 ≤ full k 0
        omega
      exact ⟨hc,hu⟩
    · rw [bill_next,bill_zero,zero_add]
      exact hh
    intro i hi
    rw [show i = 0 by omega]
    exact hh
  | n+2 =>
    have he : full k (n+2) = 4*full k n := by unfold full finish; rw [pow_add]; ring
    have hh : full k (n+1) = 2*full k n := by unfold full finish; rw [pow_succ]; ring
    obtain ⟨r,s,hr,hru,hs,hsu,hd⟩ := pair_round hc (hu.trans_eq he)
    obtain ⟨x,hx,hb,hl,hf⟩ := fixed k n r hr hru
    have hw (i) (hi : i ≤ n) : append n x s c i = x i := by
      unfold append
      split_ifs <;> first | rfl | omega
    have hm : append n x s c (n+1) = s := by simp [append]
    have hn : append n x s c (n+2) = c := by simp [append]
    refine ⟨_,hn,?_,?_,?_⟩
    · intro i hi
      rcases (show i ≤ n ∨ i = n+1 ∨ i = n+2 by omega) with hi|rfl|rfl
      · rw [hw i hi]; exact hb i hi
      · rw [hm,hh]; exact ⟨hs,hsu⟩
      rw [hn]; exact ⟨hc,hu⟩
    · rw [extend,hx,show radius (n+2) = radius n+1 by unfold radius; omega]
      omega
    intro i hi
    rcases (show i < n ∨ i = n ∨ i = n+1 by omega) with hi|rfl|rfl
    · rw [drift,hw (i+1) hi,hw i hi.le]
      exact hf i hi
    · rw [drift,hm,hw i le_rfl,hx]
      omega
    rw [drift,hn,hm]
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
