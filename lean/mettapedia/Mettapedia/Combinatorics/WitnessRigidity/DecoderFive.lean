import Mettapedia.Combinatorics.WitnessRigidity.DecoderProduct

/-!
# Failure of the one-extra-bit bound, even for indicators

A zero sum of four bits has five solutions, two missing the first bit.
Adjoin this check to any support of relative weight in (3/2, 8/5).
In a code of the conjectured width, the complement of the first bit
would extend to a quadratic indicator of density strictly between 3/8
and 1/2. Three independent copies give 125 states on twelve bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation.Five

def check : Finset (Fin 4) → F :=
  system (fun (_ : Unit) (_ : Fin 4) => 1) (fun _ => 0)

theorem check_degree : DegreeLE check 2 := by
  simpa [check] using system_degree (fun (_ : Unit) (_ : Fin 4) => 1) (fun _ => 0)

theorem check_binary : Indicator check := by
  intro x
  unfold check system
  split <;> simp

theorem check_weight : weight check = 5 := by
  unfold check
  rw [system_weight]
  simpa [hit] using hit_four

def missing (x : Points check) := 1 - bit F 0 x.val

theorem missing_hits : hits missing = 2 := by decide +kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Finset ι → F} {m : ℕ}

theorem obstruction (ge : 1 ≤ m) (lo : 3*2^m < 2*weight g) :
    ¬CanDecode (readings (times check g)) 2 (m+3) := by
  let a (z : Points (times check g)) := missing (pairPoints _ _ z).1
  have n : hits a = 2*weight g := (times_hits g missing).trans (by rw [missing_hits])
  have t : Fintype.card (Points (times check g)) = 5*weight g := by
    rw [points_size,times_weight,check_weight]
  have r : a ∈ power (readings (times check g)) 1 := by
    convert (power (readings (times check g)) 1).sub_mem (constant 1)
      (read_bit F (Subtype.val : Points (times check g) → _) (.inl 0)) using 1
    funext z
    simp [a,missing,pairPoints,bit]
  have bin (z) : a z = 0 ∨ a z = 1 := by
    simp [a,missing,bit]
    split <;> simp_all
  have u : 2^m = 2^(m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel ge]
  apply quadratic_obstruction r bin
  · rw [t,pow_add,show m+3-4=m-1 by omega]
    omega
  · rw [n,pow_add];omega
  · rw [n,t,pow_add];omega

/-- Adjoining the four-bit check preserves the strict weight bound.
The claimed degrees are exact, by the minimum distance bound. -/
theorem amplify {d : ℕ} (size : Fintype.card ι = d+m)
    (ge : 1 ≤ m) (p : DegreeLE g d) (lo : 3*2^m < 2*weight g)
    (hi : 5*weight g < 8*2^m) :
    Fintype.card (Fin 4 ⊕ ι) = (2+d)+(m+2) ∧ DegreeLE (times check g) (2+d) ∧
    (∀ e < 2+d, ¬ DegreeLE (times check g) e) ∧
    2^(m+2) < weight (times check g) ∧ weight (times check g) < 2*2^(m+2) ∧
    ¬CanDecode (readings (times check g)) 2 (m+2+1) := by
  have n : Fintype.card (Fin 4 ⊕ ι) = (2+d)+(m+2) := by
    rw [Fintype.card_sum,Fintype.card_fin]; omega
  have w : weight (times check g) = 5*weight g := by rw [times_weight,check_weight]
  have a : 2^(m+2) < weight (times check g) := by rw [w,pow_add]; omega
  have b : weight (times check g) < 2*2^(m+2) := by rw [w,pow_add]; omega
  have q := times_degree check_degree p
  exact ⟨n,q,q.tight n (by omega) b,a,b,obstruction ge lo⟩

abbrev Alphabet (t : ℕ) := Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin t

def double (t : ℕ) : Finset (Fin 4 ⊕ Fin 4 ⊕ Fin t) → F :=
  times check (times check (fun _ => 1))

def triple (t : ℕ) : Finset (Alphabet t) → F := times check (double t)

theorem counterexample (t : ℕ) :
    Fintype.card (Alphabet t) = 6 + (t+6) ∧
    Indicator (triple t) ∧ DegreeLE (triple t) 6 ∧ (∀ e < 6, ¬ DegreeLE (triple t) e) ∧
    weight (triple t) = 125 * 2^t ∧
    2^(t+6) < weight (triple t) ∧ weight (triple t) < 2*2^(t+6) ∧
    ¬CanDecode (readings (triple t)) 2 (t+7) := by
  have p : DegreeLE (double t) 4 :=
    times_degree check_degree (times_degree check_degree Cost.one.degree)
  have w : weight (double t) = 25 * 2^t := by
    rw [double,times_weight,times_weight,check_weight]
    simp [weight,Fintype.card_finset]
    omega
  have x := Nat.two_pow_pos t
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := amplify (m := t+4)
    (by simp;omega) (by omega) p (by rw [w,pow_add];omega) (by rw [w,pow_add];omega)
  exact ⟨h₁,times_binary check_binary (times_binary check_binary
    (times_binary check_binary (fun _ => .inr rfl))),h₂,h₃,by
      rw [triple,times_weight,w,check_weight];omega,h₄,h₅,h₆⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation.Five
