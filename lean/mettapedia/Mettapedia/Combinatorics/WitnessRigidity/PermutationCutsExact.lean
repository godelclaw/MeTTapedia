import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsHalf

/-!
# Exact ordinary permanent tensor rank away from characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

open IntegralPermanent

variable {n : ℕ}

theorem scaled {R : Type*} [CommRing R] {r : ℕ} {u : R}
    (h : Decomposition u n r) (v : R) : Decomposition (v*u) n r := by
  obtain ⟨c,a,b⟩ := h
  refine ⟨fun i => v * c i,a,?_⟩
  intro x
  simp_rw [mul_assoc,← mul_sum]
  rw [b x]
  simp [mul_ite]

theorem half_floor {R : Type*} [CommRing R] (p : R →+* K) {d : R} {r : ℕ}
    (nz : p d ≠ 0) (h : Decomposition d (n+1) r) : 2^n ≤ r := by
  obtain ⟨c,a,b⟩ := h
  simpa only [Fintype.card_fin,Nat.succ_sub_one] using
    permanent nz (Nat.succ_ne_zero _) (reduce b p)

theorem clears (n : ℕ) {d : ℤ} (h : (2:ℤ)^n ∣ d) (nz : d ≠ 0) :
    IsLeast {r | Decomposition d (n+1) r} (2^n) := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨by rw [mul_comm]; exact scaled (glynn n) m,?_⟩
  exact fun _ e => half_floor (Int.castRingHom ℚ) (by simpa using nz) e

theorem unscaled {R : Type*} [CommRing R] (n : ℕ) (u : IsUnit (2 : R)) :
    Decomposition (1:R) (n+1) (2^n) := by
  obtain ⟨c,a,h⟩ := glynn n
  have b := cast_formula h R
  rw [Int.cast_pow,Int.cast_ofNat] at b
  obtain ⟨v,e⟩ := isUnit_iff_exists_inv'.mp (u.pow n)
  rw [← e]
  exact scaled ⟨_,_,b⟩ v

theorem exact_rank (n : ℕ) (two : (2 : K) ≠ 0) {d : K} (nz : d ≠ 0) :
    IsLeast {r | Decomposition d (n+1) r} (2^n) := by
  have h := scaled (unscaled n (isUnit_iff_ne_zero.mpr two)) d
  rw [mul_one] at h
  exact ⟨h,fun _ e => half_floor (RingHom.id K) nz e⟩

theorem rational_four : IsLeast {r | Decomposition (1:ℚ) 4 r} 8 :=
  exact_rank 3 (by norm_num) one_ne_zero

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
