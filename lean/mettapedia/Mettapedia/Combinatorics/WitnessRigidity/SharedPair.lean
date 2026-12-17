import Mettapedia.Combinatorics.WitnessRigidity.SharedSystem

/-!
# Single letters and two-site corrections

All six nonzero letters at a site have the same auxiliary vector.
For distinct sites the correction subtracts one from the last trit.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared

variable {I : Type*} [DecidableEq I] {i j : I}

def one (i : I) (a b : F) : Input I :=
  (Pi.single i a, Pi.single i b, Pi.single i 2, 1)

def repair (I : Type*) : Input I := (0,0,0,-1)

def value (i j : I) (b d : F) : Output I :=
  (Pi.single i 2 + Pi.single j 2, Pi.single i b + Pi.single j d, 1)

variable [Fintype I]

theorem single_sum (i : I) (v : F) : (∑ l, Pi.single i v l) = v := by
  simp [Pi.single_apply]

theorem site_ok (i : I) {a : F} (nz : a ≠ 0) (b : F) :
    system (one i a b) = 0 := by
  have ha : a^2 = 1 := (show ∀ x : F, x ≠ 0 → x^2 = 1 by decide) _ nz
  have four : (1+1:F)*2 = 1 := by decide
  apply Prod.ext
  · ext l
    by_cases h : l = i <;> simp [system,one,Pi.single_apply,h,ha,four]
  apply Prod.ext
  · ext l
    by_cases h : l = i <;> simp [system,one,Pi.single_apply,h,← one_add_one_eq_two]
  change 1 - (∑ l, Pi.single i (2:F) l)^2 = 0
  rw [single_sum]
  decide

theorem pair_value (ne : i ≠ j) (a b c d : F) :
    polar system (one i a b) (one j c d) = value i j b d := by
  rw [bilinear]
  apply Prod.ext
  · ext l
    by_cases k : l = i
    · simp [one,value,k,ne]
    simp [one,value,k,add_comm]
  apply Prod.ext
  · ext l
    by_cases k : l = i
    · simp [one,value,k,ne]
    simp [one,value,k]
  change -2 * (∑ l, Pi.single i (2:F) l) * (∑ l, Pi.single j (2:F) l) = 1
  rw [single_sum,single_sum]
  decide

omit [DecidableEq I] in
theorem corrects (p : Input I) :
    polar system p (repair I) = (-p.2.2.1, -p.2.1, 0) := by
  rw [bilinear]
  ext i <;> simp [repair]

theorem pair_ok (ne : i ≠ j) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (b d : F) :
    system (one i a b + one j c d + repair I) = 0 := by
  have q : system (one i a b + one j c d) = value i j b d := by
    simpa [polar,zero,site_ok i ha,site_ok j hc] using pair_value ne a b c d
  have u := corrects (one i a b + one j c d)
  have v : system (repair I) = (0,0,-1) := by ext <;> simp [system,repair]
  unfold polar at u
  rw [q,zero,v,sub_zero] at u
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at u
  rw [u]
  ext <;> simp [one,value]

theorem unique_pair (ne : i ≠ j) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (b d : F)
    (w : Vec I) (h : F) :
    system (Pi.single i a + Pi.single j c,Pi.single i b + Pi.single j d,w,h) = 0 ↔
      (w,h) = (Pi.single i 2 + Pi.single j 2,1) := by
  have u : system (Pi.single i a + Pi.single j c,Pi.single i b + Pi.single j d,
      Pi.single i 2 + Pi.single j 2,1) = 0 := by
    simpa [one,repair,Prod.mk_add_mk] using pair_ok ne ha hc b d
  have h := (solution ..).mp u
  rw [solution,← h.1,and_iff_left h.2]

end Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared
