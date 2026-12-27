import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# One prescribed phase quotient for each pair of indices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

def Hits (m : ℕ) (a : Fin n → ℂ) (q : Fin n → Fin n → ℂ) :=
  ∀ s : Finset (Fin n), s.Nonempty → ∀ f : Fin n → ℂ,
    (∀ i ∈ s, f i ^ m = 1) → (∑ i ∈ s, a i * f i) = 0 →
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i = q i j * f j

def Universal (m : ℕ) :=
  ∀ n : ℕ, ∀ a : Fin n → ℂ, (∀ i, a i ≠ 0) →
    ∃ q, (∀ i j, q i j ^ m = 1) ∧ Hits m a q

theorem Hits.pair (h : Hits m a q) (e : i < j)
    (pa : α ^ m = 1) (pb : β ^ m = 1)
    (zero : a i * α + a j * β = 0) : α = q i j * β := by
  let f (k : Fin n) := if k = i then α else β
  have fi : f i = α := by simp [f]
  have fj : f j = β := by simp [f,e.ne']
  have ok : ∀ k ∈ ({i,j} : Finset (Fin n)), f k ^ m = 1 := by
    simp [fi,fj,pa,pb]
  obtain ⟨u,hu,v,hv,lt,r⟩ :=
    h {i,j} (by simp) f ok (by simp [e.ne,fi,fj,zero])
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | omega | simpa [fi,fj] using r

theorem Hits.three (h : Hits m a q) (ij : i < j) (jk : j < k)
    (pa : α ^ m = 1) (pb : β ^ m = 1) (pc : γ ^ m = 1)
    (zero : a i * α + (a j * β + a k * γ) = 0) :
    α = q i j * β ∨ α = q i k * γ ∨ β = q j k * γ := by
  let f (v : Fin n) := if v = i then α else if v = j then β else γ
  have ik := ij.trans jk
  have fi : f i = α := by simp [f]
  have fj : f j = β := by simp [f,ij.ne']
  have fk : f k = γ := by simp [f,ik.ne',jk.ne']
  have ok : ∀ v ∈ ({i,j,k} : Finset (Fin n)), f v ^ m = 1 := by
    simp [fi,fj,fk,pa,pb,pc]
  obtain ⟨u,hu,v,hv,lt,r⟩ :=
    h {i,j,k} (by simp) f ok (by simp [ij.ne,ik.ne,jk.ne,fi,fj,fk,zero])
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | omega | (simp only [fi,fj,fk] at r; tauto)

theorem power_dvd (e : z^n = 1) (dvd : n ∣ m) : z^m = 1 := by
  obtain ⟨k,rfl⟩ := dvd
  rw [pow_mul,e,one_pow]

theorem Hits.equal (h : Hits m a q) (even : Even m) (ij : i < j) (e : a i = a j) :
    q i j = -1 := by
  simpa using (h.pair ij (Even.neg_one_pow even) (one_pow m)
    (by simp [e])).symm

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
