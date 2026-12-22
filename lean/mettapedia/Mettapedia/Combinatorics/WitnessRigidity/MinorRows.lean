import Mettapedia.Combinatorics.WitnessRigidity.MinorExchange

/-!
# Expand a determinant by choosing one summand per row
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

abbrev Pick (k n : ℕ) := Fin k → Option (Fin n)

def power : Option (Fin n) → Power n
  | none => 0
  | some i => Finsupp.single i 1

def index (s : Pick k n) := ∑ i, power (s i)

def changed (s : Pick k n) := univ.filter (fun i => (s i).isSome)

theorem index_degree (s : Pick k n) : Finsupp.degree (index s) = #(changed s) := by
  rw [index,map_sum,changed,card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> simp [power,Finsupp.degree_single]

def input (k : ℕ) (u : Option (Fin n)) : Table k n := monomial (power u) 1

theorem product_input (s : Pick k n) :
    (∏ i, input k (s i)) = monomial (index s) 1 := by
  suffices h : ∀ a : Finset (Fin k),
      (∏ i ∈ a, input k (s i)) = monomial (∑ i ∈ a, power (s i)) 1 from h univ
  intro a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i t u h =>
    rw [prod_insert u,sum_insert u,h,input,monomial_mul_monomial,one_mul]

def patch (J : Square k (Test k)) (A : Fin n → Square k F) (s : Pick k n) :
    Square k (Test k) :=
  Matrix.of fun i j => Option.elim (s i) (J i j) (fun d => C (A d i j))

def pencil (J : Square k (Test k)) (A : Fin n → Square k F) : Square k (Table k n) :=
  Matrix.of fun i j => C (J i j) + ∑ d, X d * C (C (A d i j))

def chunk (J : Square k (Test k)) (A : Fin n → Square k F) (i : Fin k)
    (u : Option (Fin n)) (j : Fin k) : Table k n :=
  input k u * C (Option.elim u (J i j) (fun d => C (A d i j)))

theorem assembled (J : Square k (Test k)) (A : Fin n → Square k F) :
    pencil J A = Matrix.of (fun i => ∑ u, chunk J A i u) := by
  ext i j
  rw [pencil,Matrix.of_apply,Matrix.of_apply,Finset.sum_apply,Fintype.sum_option]
  simp [chunk,input,power,X]

theorem determinant (J : Square k (Test k)) (A : Fin n → Square k F) :
    (pencil J A).det = ∑ s : Pick k n,
      monomial (index s) (patch J A s).det := by
  rw [assembled]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ u, chunk J A i u) = _
  rw [MultilinearMap.map_sum _ (chunk J A)]
  apply sum_congr rfl
  intro s _
  let M := (C : Test k →+* Table k n).mapMatrix (patch J A s)
  change (Matrix.of fun i j => input k (s i) * M i j).det = _
  rw [Matrix.det_mul_column,product_input]
  unfold M
  rw [← RingHom.map_det,mul_comm,C_mul_monomial,mul_one]

end Mettapedia.Combinatorics.WitnessRigidity.Minor
