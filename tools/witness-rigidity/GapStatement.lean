import Mettapedia.Combinatorics.WitnessRigidity.Ternary

open Mettapedia.Combinatorics.WitnessRigidity

/-- All three conjuncts in OpenGoat 96314042c9e2. -/
theorem OG.S5014c065806e391d13603408ef3a5130 :
    (∀ (K : Type) [Field K] [DecidableEq K] (n d : ℕ) (f : Finset (Fin n) → K),
      (∀ S : Finset (Fin n), d < S.card → (∑ T ∈ S.powerset, (-1:K)^T.card * f T) = 0) →
      let w := (Finset.univ.filter fun s => f s ≠ 0).card
      w = 0 ∨ 2^d*w = 2^n ∨ 5*2^n ≤ 4*(2^d*w)) ∧
    (∀ (n r : ℕ) (a : Fin r → Fin n → ZMod 3) (b : Fin r → ZMod 3),
      let w := (Finset.univ.filter fun s : Finset (Fin n) => ∀ i, (∑ j ∈ s, a i j) = b i).card
      w = 0 ∨ 4^r*w = 2^n ∨ 5*2^n ≤ 4*(4^r*w)) ∧
    let hit := fun n : ℕ => Finset.univ.filter fun s : Finset (Fin n) => (s.card : ZMod 3) = 0
    ∀ k u : ℕ, Fintype.card (↥(hit 4) × (Fin k → ↥(hit 2)) × (Fin u → Bool)) = 5*2^u := by
  refine ⟨?_, ?_, padded⟩
  · intro K _ _ n d f hf
    have hg := DegreeLE.gap (f := f) (d := d) hf
    rw [Fintype.card_fin] at hg
    exact hg
  · intro n r a b
    have hw : weight (system a b) =
        (Finset.univ.filter fun s : Finset (Fin n) => ∀ i, (∑ j ∈ s, a i j) = b i).card := by
      simp [weight, system]
    have hg := (system_degree a b).gap
    rw [hw, Fintype.card_fin, Fintype.card_fin, pow_mul, show (2:ℕ)^2 = 4 from rfl] at hg
    exact hg
