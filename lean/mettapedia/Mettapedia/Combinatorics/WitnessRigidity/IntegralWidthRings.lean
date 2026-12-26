import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthSquare
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The exact width over every nontrivial commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

open PowerElementary
variable {n k r w : ℕ} (S : Type*) [CommRing S]

noncomputable def minimum (n k r : ℕ) :=
  if 2 ≤ n ∧ r = 1 ∧ k = 1 ∧ (2 : S) = 0 then 2 else width ℚ n k r

theorem in_field (L : Type*) [Field L] (n k r : ℕ) :
    minimum L n k r = width L n k r := by
  by_cases hn : 2 ≤ n
  · have ne : ¬ n ≤ 1 := by omega
    by_cases h : r = 1 ∧ k = 1
    · obtain ⟨rfl,rfl⟩ := h
      norm_num [minimum,width,peak,tick,hn,ne]
      split_ifs <;> rfl
    · have h' : ¬ (2 ≤ n ∧ r = 1 ∧ k = 1 ∧ (2 : L) = 0) := fun z => h ⟨z.2.1,z.2.2.1⟩
      simp only [minimum,ite_eq_right h',width,peak,ite_eq_right h]
  · simp [minimum,hn,width,show n ≤ 1 by omega]

theorem reduce_two (h : (2 : S) = 0) (hn : 0 < n) (hk : k ≤ n)
    (hr : 0 < r) (hw : 0 < w) (le : width (ZMod 2) n k r ≤ w) :
    Realizes (table (r+1) (target S n k r)) w := by
  have div : ringChar S ∣ 2 := (CharP.cast_eq_zero_iff S (ringChar S) 2).mp (by simpa)
  apply reduce (ZMod.castHom div S)
  rw [← any_iff (box _ _ _ _),exact_width _ hn hk hr hw]
  exact le

theorem ring_upper (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r)
    (hw : 0 < w) (le : minimum S n k r ≤ w) :
    Realizes (table (r+1) (target S n k r)) w := by
  rw [minimum] at le
  split at le
  next e =>
    apply reduce_two S e.2.2.2 hn hk hr hw
    rw [← in_field,minimum,ite_eq_left ⟨e.1,e.2.1,e.2.2.1,by decide⟩]
    exact le
  next => exact universal S hn hk hr hw le

theorem quotient_lower [Nontrivial S] (hn : 0 < n) (hk : k ≤ n)
    (hr : 0 < r) (hw : 0 < w) (h : Realizes (table (r+1) (target S n k r)) w) :
    ∃ I : Ideal S, I.IsMaximal ∧ minimum (S ⧸ I) n k r ≤ w := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field I
  refine ⟨I,hI,?_⟩
  rw [in_field,← exact_width _ hn hk hr hw,any_iff (box _ _ _ _)]
  exact reduce (Ideal.Quotient.mk I) h

theorem ring_lower [Nontrivial S] (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r)
    (hw : 0 < w) (h : Realizes (table (r+1) (target S n k r)) w) :
    minimum S n k r ≤ w := by
  obtain ⟨I,_,le⟩ := quotient_lower S hn hk hr hw h
  rw [minimum] at le ⊢
  split at le
  next e =>
    obtain ⟨hn',rfl,rfl,_⟩ := e
    split
    next => exact le
    next bad =>
      have two : (2 : S) ≠ 0 := fun z => bad ⟨hn',rfl,rfl,z⟩
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn'
      have bound : 3 ≤ w := by
        rw [add_comm 2 m] at h
        exact square_lower S (m := m+1) (q := 1) (by omega) (by omega) two h
      have ne : ¬ 2+m ≤ 1 := by omega
      norm_num [width,ne,peak,tick]
      exact bound
  next hq =>
    rw [ite_eq_right]
    · exact le
    · rintro ⟨a,b,c,t⟩
      exact hq ⟨a,b,c,by simpa only [map_ofNat,map_zero] using congrArg (Ideal.Quotient.mk I) t⟩

theorem ring_width [Nontrivial S] (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r)
    (hw : 0 < w) : AnyDegree (target S n k r) w ↔ minimum S n k r ≤ w := by
  rw [any_iff (box S n k r)]
  exact ⟨ring_lower S hn hk hr hw, ring_upper S hn hk hr hw⟩

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
