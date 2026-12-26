import Mettapedia.Combinatorics.WitnessRigidity.VertexFactorLower

/-!
# A table with all trace coefficients equal to one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
open Finset Matrix PrefixRank Polynomial CentralTrace
open scoped Classical

variable {E K : Type*} [Field K] {n a b s t i j : ℕ}

noncomputable section

def uniform (K E : Type*) [Field K] (d : ℕ) (u : List E) : K :=
  if u.length ≤ d then 1 else 0

theorem short : Short n (uniform K E n) :=
  fun _ h => by simp [uniform,h.not_ge]

open BezoutWidth

theorem one_coordinate : Through (face (uniform K E n) i (n-i)) 1 := by
  let l (u : List E) : K := if u.length ≤ min i n then 1 else 0
  let r (v : List E) : K := if v.length ≤ n-i then 1 else 0
  have e : face (uniform K E n) i (n-i) = Matrix.of fun u v => l u * r v := by
    ext u v
    simp only [face,Matrix.of_apply,uniform,l,r,List.length_append]
    split_ifs <;> simp <;> omega
  rw [e]
  exact Through.one l r

theorem positive (h : Through (face (uniform K E n) i j) s) : 0 < s := by
  by_contra! hle
  obtain rfl := Nat.eq_zero_of_le_zero hle
  obtain ⟨L,G,e⟩ := h
  simpa [face,uniform,mul_apply] using congrArg (fun M => M [] []) e

theorem geometric (x : E) :
    ray x n (uniform K E n) = ∑ r ∈ range (n+1), (X : K[X])^r := by
  apply sum_congr rfl
  intro r hr
  simp [uniform,Nat.le_of_lt_succ (mem_range.mp hr)]

theorem exact_size [Fintype E] (x : E)
    (ir : Irreducible (ray x (n+1) (uniform K E (n+1))))
    (degree : (ray x (n+1) (uniform K E (n+1))).natDegree = n+1) :
    Minimum (n+1) (uniform K E (n+1)) (2*(n+1)) (fun _ => 1) := by
  have p := upper (R := K) (f := uniform K E (n+1)) short (fun _ => 1)
    (fun _ _ _ => one_coordinate)
  have eq : 2 + internal n (fun _ => 1) + n = 2*(n+1) := by
    simp [internal]
    omega
  rw [eq] at p
  refine ⟨⟨p,fun _ q => size x q ir degree⟩,?_⟩
  intro i
  exact ⟨one_coordinate,fun _ h => positive h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
