import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthBound

/-!
# Minor obstructions over rings with zero divisors

A nonzero minor of order d excludes every factorization through
fewer than d coordinates. No cancellation or division is needed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {S : Type*} [CommRing S] {w d : ℕ}

theorem inner_det (L : Matrix (Fin d) (Fin w) S) (B : Matrix (Fin w) (Fin d) S)
    (lt : w < d) : (L * B).det = 0 := by
  let e := Fin.castLEEmb lt.le
  let A : Matrix (Fin d) (Fin d) S :=
    Matrix.of fun i => Function.extend e (L i) (fun _ => 0)
  let C : Matrix (Fin d) (Fin d) S :=
    Matrix.of (Function.extend e B (fun _ => 0))
  have eq : L * B = A * C := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro t out
      have z : A i t = 0 := Function.extend_apply' (L i) (fun _ => 0) t out
      rw [z,zero_mul]
    · intro t
      have a : A i (e t) = L i t := e.injective.extend_apply (L i) (fun _ => 0) t
      have b : C (e t) = B t := e.injective.extend_apply B (fun _ => 0) t
      rw [a,b]
  let last : Fin d := ⟨w,lt⟩
  have out : last ∉ Set.range e := by
    rintro ⟨i,h⟩
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)
  have z : A.det = 0 := det_eq_zero_of_column_eq_zero last
    (fun i => Function.extend_apply' (L i) (fun _ => 0) last out)
  rw [eq,det_mul,z,zero_mul]

theorem minor_bound {m q : ℕ} {E : Type*} {f : Word E (m+q) → S}
    (h : Realizes f w) (a : Fin d → Word E m) (b : Fin d → Word E q)
    (nz : (Matrix.of fun i j => f (Fin.append (a i) (b j))).det ≠ 0) : d ≤ w := by
  obtain ⟨M,u,v,eq⟩ := h
  let L : Matrix (Fin d) (Fin w) S :=
    Matrix.of fun i t => run (fun p => M (Fin.castAdd q p)) (a i) u t
  let B : Matrix (Fin w) (Fin d) S :=
    Matrix.of fun t j => run (fun p => M (Fin.natAdd m p)) (b j) t v
  have e : (Matrix.of fun i j => f (Fin.append (a i) (b j))) = L * B := by
    ext i j
    simp [eq,run_append,L,B,Matrix.mul_apply]
  rw [e] at nz
  exact le_of_not_gt fun lt => nz (inner_det L B lt)

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
