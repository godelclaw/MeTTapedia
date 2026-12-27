import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalLocalPrice

/-!
# The price of changing a marginal while fixing all its faces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

def agreementSet (t : Finset V) (a b : V → A) := t.filter (fun i => b i = a i)

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem expansion (t : Finset V) (a b : V → A) :
    (∑ s ∈ t.powerset, if Agrees s b a then (-2 : ℤ) ^ s.card else 0) =
      (-1 : ℤ) ^ (agreementSet t a b).card := by
  have he : t.powerset.filter (fun s => Agrees s b a) = (agreementSet t a b).powerset := by
    ext s
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h i hi => mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩,
      fun h => ⟨fun _ hi => (mem_filter.mp (h hi)).1,fun _ hi => (mem_filter.mp (h hi)).2⟩⟩
  rw [← sum_filter,he]
  have h := prod_one_add (agreementSet t a b) (f := fun _ => (-2 : ℤ))
  simpa only [prod_const,show (1 : ℤ) + -2 = -1 by decide] using h.symm

theorem contrast (t : Finset V) (a : V → A) (w : (V → A) → ℤ) :
    ∑ s ∈ t.powerset, (-2 : ℤ) ^ s.card * observe w s a =
      ∑ b, (-1 : ℤ) ^ (agreementSet t a b).card * w b := by
  simp only [observe,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simpa only [sum_mul,ite_mul,zero_mul] using congrArg (· * w b) (expansion t a b)

theorem bound (t : Finset V) (a : V → A) (w : (V → A) → ℤ) :
    |∑ s ∈ t.powerset, (-2 : ℤ) ^ s.card * observe w s a| ≤ variation w := by
  rw [contrast]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp [variation,abs_mul,abs_pow]

/-- Every proper face only has to vanish at the chosen pattern. -/
theorem trade (h : ∀ s, s ⊂ t → observe w s a = 0) :
    2 ^ t.card * |observe w t a| ≤ variation w := by
  have he := bound t a w
  rw [sum_eq_single t] at he
  · simpa only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] using he
  · intro s hs hn
    rw [h _ (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩),mul_zero]
  · simp

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
