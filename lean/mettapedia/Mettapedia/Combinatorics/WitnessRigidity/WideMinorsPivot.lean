import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsShear

/-!
# Testing membership in a rectangular row space without division

A row passes the test if it annihilates the cofactor vector on every
list of one more column than the rank. Even when columns repeat, an
arbitrary pivot gives a single expansion valid on all columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

abbrev Table (r : ℕ) (J R : Type*) := Matrix (Fin r) J R

variable [CommRing R] {A B : Table r J R} {v : J → R}

def minors (A : Table r J R) (c : Fin r → J) := (A.submatrix id c).det

def Large (A : Table r J R) := ∃ c, minors A c ≠ 0

def Member (A : Table r J R) (v : J → R) :=
  ∀ c : Fin (r+1) → J, (v ∘ c) ⬝ᵥ cof (A.submatrix id c) = 0

def Within (B A : Table r J R) := ∀ i, Member A (B i)

theorem reflexive (A : Table r J R) : Within A A :=
  fun i c => annihilates (A.submatrix id c) i

theorem read (A : Table r J R) (u : Fin (r+1) → J) (i : Fin (r+1)) :
    cof (A.submatrix id u) i = (-1)^i.val * minors A (u ∘ i.succAbove) := rfl

theorem root (A : Table r J R) (c : Fin r → J) (j : J) :
    cof (A.submatrix id (Fin.cons j c)) 0 = minors A c := by
  rw [read,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  have h : (Fin.cons j c : Fin (r+1) → J) ∘ Fin.succ = c := by ext; simp
  rw [h]

omit [CommRing R] in
theorem slice_update (A : Table r J R) (c : I → J) (i : Fin r) (v : J → R) :
    (A.updateRow i v).submatrix id c = (A.submatrix id c).updateRow i (v ∘ c) := by
  ext l j
  by_cases e : l = i <;> simp [e]

theorem Member.expand (h : Member A v) (c : Fin r → J) :
    ∑ i, minors (A.updateRow i v) c • A i = minors A c • v := by
  funext j
  let u : Fin (r+1) → J := Fin.cons j c
  let z : Row r R := Pi.single (0 : Fin (r+1)) (1 : R)
  have e := row_expansion (border (A.submatrix id u) z) (v ∘ u)
  rw [Fin.sum_univ_succ, update_zero, evaluate, h u, zero_smul, zero_add] at e
  simp only [border_succ,border_update,← slice_update, z,read_cof, u,root] at e
  simpa only [Finset.sum_apply,Pi.smul_apply,submatrix_apply,Function.comp_apply,
    id_eq, u, Fin.cons_zero] using congrFun e 0

theorem Within.factor (h : Within B A) (c : Fin r → J) :
    ∃ T : Matrix (Fin r) (Fin r) R, T * A = minors A c • B := by
  let T := Matrix.of fun i j => minors (A.updateRow j (B i)) c
  refine ⟨T,Matrix.ext fun i j => ?_⟩
  simpa only [Matrix.mul_apply, T, Matrix.of_apply, Matrix.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using congrFun ((h i).expand c) j

theorem scalar_minors {d : R} {T : Matrix (Fin r) (Fin r) R}
    (e : T * A = d • B) (c : Fin r → J) :
    T.det * minors A c = d^r * minors B c := by
  have eq := congrArg (fun M : Table r J R => (M.submatrix id c).det) e
  change ((T*A).submatrix id c).det = ((d • B).submatrix id c).det at eq
  rw [Matrix.submatrix_mul T A id id c Function.bijective_id,
    submatrix_id_id,det_mul,submatrix_smul] at eq
  change T.det * minors A c = (d • (B.submatrix id c)).det at eq
  rwa [det_smul,Fintype.card_fin] at eq

theorem Within.ratio [IsDomain R] (h : Within B A) (ha : Large A) (hb : Large B) :
    ∃ d e : R, d ≠ 0 ∧ e ≠ 0 ∧ ∀ c, d * minors A c = e * minors B c := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨T,hT⟩ := h.factor c
  have hp := pow_ne_zero r hc
  exact ⟨T.det,_,left_ne_zero_of_mul ((scalar_minors hT j).symm ▸ mul_ne_zero hp hj),
    hp,scalar_minors hT⟩

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
