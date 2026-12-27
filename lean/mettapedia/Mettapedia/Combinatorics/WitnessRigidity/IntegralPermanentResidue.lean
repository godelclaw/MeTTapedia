import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentExact

/-!
# Change of coefficient ring and the exact rank over rings with a binary residue field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem reduce {d : R} {c : T → R} {A : T → Array2 n R}
    (h : Formula d c A) (p : R →+* S) :
    Formula (p d) (fun t => p (c t)) (fun t i j => p (A t i j)) := by
  intro u
  simpa only [map_sum,map_mul,map_prod,apply_ite p,map_zero] using congrArg p (h u)

theorem any_upper (d : R) (n : ℕ) : Decomposition d n (2^n-n) := by
  obtain ⟨c,A,h⟩ := upper 1 n
  have b := cast_formula h R
  rw [Int.cast_one] at b
  refine ⟨fun i => d * (c i : R),fun t i j => (A t i j : R),?_⟩
  intro u
  simp_rw [mul_assoc,← mul_sum]
  rw [b u]
  simp [mul_ite]

theorem residue_exact (p : R →+* F) {d : R} (a : p d ≠ 0) (n : ℕ) :
    IsLeast {r | Decomposition d n r} (2^n-n) := by
  refine ⟨any_upper d n,?_⟩
  rintro r ⟨c,A,h⟩
  simpa only [Fintype.card_fin] using binary_floor (reduce h p) a

theorem even_modulus {m : ℕ} (a : 2 ∣ m) (n : ℕ) :
    IsLeast {r | Decomposition (1 : ZMod m) n r} (2^n-n) :=
  residue_exact (ZMod.castHom a F) (by rw [map_one]; exact one_ne_zero) n

theorem mod_four : IsLeast {r | Decomposition (1 : ZMod 4) 4 r} 12 :=
  even_modulus (by decide) 4

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
