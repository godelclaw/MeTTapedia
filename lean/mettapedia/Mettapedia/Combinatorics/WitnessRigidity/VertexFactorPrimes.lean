import Mettapedia.Combinatorics.WitnessRigidity.VertexFactorUniform
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Equality in the additive upper bound for arbitrarily large degrees

When d+1 is prime, the polynomial on a ray of the uniform table
is the cyclotomic polynomial of that prime index.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
open Finset Matrix PrefixRank Polynomial CentralTrace
open scoped Classical

variable {E K : Type*} [Field K] {n a b s t i j : ℕ}

noncomputable section

theorem prime_size [Fintype E] (x : E) (hp : (n+2).Prime) :
    Minimum (n+1) (uniform ℚ E (n+1)) (2*(n+1)) (fun _ => 1) := by
  let _ : Fact (n+2).Prime := ⟨hp⟩
  apply exact_size x
  · rw [geometric,← cyclotomic_prime]
    exact cyclotomic.irreducible_rat hp.pos
  · rw [geometric,← cyclotomic_prime,natDegree_cyclotomic,Nat.totient_prime hp]
    omega

theorem equality (hp : (n+2).Prime) :
    ∃ (f : List Bool → ℚ) (s : ℕ) (w : ℕ → ℕ),
      Minimum (n+1) f s w ∧ (∀ i, w i = 1) ∧ s = total (n+1) w + n := by
  refine ⟨_,_,_,prime_size false hp,fun _ => rfl,?_⟩
  simp [total]
  omega

theorem unbounded (b : ℕ) :
    ∃ d ≥ b, Minimum d (uniform ℚ Bool d) (2*d) (fun _ => 1) := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (b+2)
  have e : (p-2)+2 = p := by omega
  exact ⟨p-2+1,by omega,prime_size false (e.symm ▸ hp)⟩

theorem central_power (d : ℕ) :
    Minimum d (atom K ([] : List E)) (d+1) (fun _ => 1) := by
  obtain ⟨w,m,_⟩ := sharp (R := K) ([] : List E) d
  have p : Minimum d (atom K ([] : List E)) (d+1) w := by simpa using m
  have e : w = fun _ => 1 := by
    funext j
    apply le_antisymm
    · exact (p.2 j).2 _ (by simpa [count] using
        (sufficient (R := K) (i := j) (j := d-j) ([] : List E)))
    · simpa [count] using required ([] : List E) (p.2 j).1
  rwa [← e]

theorem same_ranks (hp : (n+2).Prime) :
    let w : ℕ → ℕ := fun _ => 1
    Minimum (n+1) (atom ℚ ([] : List Bool)) (n+2) w ∧
    Minimum (n+1) (uniform ℚ Bool (n+1)) (2*(n+1)) w :=
  ⟨central_power _,prime_size false hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
