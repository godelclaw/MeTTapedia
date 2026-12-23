import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalIdentification

/-!
# Estimating the optimal fixed-order reward from all joint local statistics
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
open MaskPrice MaskPrice.TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p f : Word G → Bool} {ψ : Equiv.Perm G}
variable {a : NZ G} {j k n b : ℕ} {c : ℝ}

/-- Multiplicative accuracy in both directions. The estimator has no time limit,
and is given all the scores of the specified depth on the hidden task. -/
def Estimable (p : Word G → Bool) (a : NZ G) (j : ℕ) (c : ℝ) :=
  0 ≤ c ∧ ∃ est : ((Bool × ℕ → QueryTree (Site G) Bool ℤ j) → ℤ) → ℝ,
    ∀ (u : Equiv.Perm G) (b : ℕ), FixedMaximum p u a b →
      let z := est (table j (observed (test u p) 2))
      b ≤ c * z ∧ z ≤ c * b

theorem fixed_exists (p : Word G → Bool) (ψ : Equiv.Perm G) (a : NZ G) :
    ∃ b, FixedMaximum p ψ a b := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun s => paid a (leave (test ψ p) s))
    univ_nonempty
  exact ⟨_,fun t => hs t (mem_univ t),s,rfl⟩

theorem range_bound (h : Binary G) (hp : Alternates p) (ha : FixedMaximum p ψ a b) :
    4 * volume G ≤ b ∧ b ≤ 2 * (volume G * Fintype.card G) := by
  obtain ⟨hu,s,hs⟩ := ha
  have he := hu (pair a (mate ψ a 0))
  rw [fixed_pay h hp] at he
  constructor
  · apply le_trans _ he
    calc
      _ = 2 * (volume G * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (two_colors h _ _))
  have hh := optimal hp ψ a (record_leave _ s)
  rwa [hs,exception_count h] at hh

theorem constant_estimate (h : Binary G) (hp : Alternates p)
    (hn : Fintype.card G = 2 * n^2) (hc : (n : ℝ) ≤ c) : Estimable p a j c := by
  have hp' : 0 ≤ c := le_trans (by positivity) hc
  refine ⟨hp',fun _ => (n : ℝ) * (4 * volume G),?_⟩
  intro u b hb
  obtain ⟨he,hh⟩ := range_bound h hp hb
  rw [hn] at hh
  have h₁ : (4 : ℝ) * volume G ≤ b := by exact_mod_cast he
  have h₂ : (b : ℝ) ≤ 2 * (volume G * (2 * (n : ℝ)^2)) := by exact_mod_cast hh
  refine ⟨h₂.trans ?_,mul_le_mul hc h₁ (by positivity) hp'⟩
  calc
    _ = (n : ℝ) * (n * (4 * (volume G : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem necessary (h : Comparison p ψ a (n^2) b)
    (hs : Same j (observed (test (Equiv.refl G) p) 2) (observed (test ψ p) 2))
    (hc : Estimable p a j c) : (n : ℝ) ≤ c := by
  obtain ⟨hc,est,hest⟩ := hc
  have hh := (hest _ _ h.base_fixed).1
  rw [same_table.mpr hs] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left (hest _ _ h.changed_fixed).2 hc)
  push_cast at he
  have hb : (0 : ℝ) < b := by exact_mod_cast h.pos
  have hsq : (n : ℝ)^2 ≤ c^2 :=
    le_of_mul_le_mul_right (by rw [sq c,mul_assoc]; exact he) hb
  nlinarith

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
