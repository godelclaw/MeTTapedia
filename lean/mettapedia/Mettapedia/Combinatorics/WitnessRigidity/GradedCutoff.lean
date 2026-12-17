import Mettapedia.Combinatorics.WitnessRigidity.GradedTransfer

/-!
# A single strict reduction cuts off the whole tail

When the local products of length t+1 are all available globally
at degree t, every higher local degree drops as well. This gives
a test for a fractional cover using just one inclusion per family.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Observation

variable {I X K B : Type*} [Field K] [Fintype I] [Fintype X] [Fintype B]
  {c : (I →₀ ℕ) →+ ℕ} {v : I → X → K} {A : Finset I} {d r t : ℕ}

omit [Fintype X] in
theorem succ (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (n : ℕ) :
    cheaper v c (n+1) = space v c univ n := by
  simp [cheaper,space]

omit [Fintype X] in
theorem mono {T : Finset I} {m : ℕ} (a : A ⊆ T) (b : d ≤ m) :
    space v c A d ≤ space v c T m := by
  apply Submodule.span_mono
  apply Set.image_mono
  exact fun _ h => ⟨h.1.trans a,h.2.trans b⟩

theorem profile_le (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (A : Finset I) (d : ℕ) :
    profile v c A d ≤ finrank K (space v c A d) := by
  induction d with
  | zero =>
    simp [profile,gain]
    exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)
  | succ n ih =>
    rw [profile,sum_range_succ,gain]
    let U := space v c A (n+1)
    let W := cheaper v c (n+1)
    have cut : space v c A n ≤ U ⊓ W := by
      exact le_inf (mono (Subset.refl _) (by omega))
        (by rw [show W = _ from succ v c n]; exact mono (subset_univ _) le_rfl)
    have sm := Submodule.finrank_mono cut
    have eq := Submodule.finrank_sup_add_finrank_inf_eq U W
    change profile v c A n + (finrank K ↥(U ⊔ W) - finrank K W) ≤ finrank K U
    have := Submodule.finrank_mono (show W ≤ U ⊔ W from le_sup_right)
    omega

omit [Fintype X] in
theorem iterate {V W : Set (X → K)} (sub : V ⊆ W)
    (low : power V (t+1) ≤ power W t) (h : t ≤ d) :
    power V (d+1) ≤ power W d := by
  induction d, h using Nat.le_induction with
  | base => exact low
  | succ n _ ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,u,hu,rfl⟩
    rcases k with _|k
    · simpa using constant (X := X) (V := W) (d := n+1) 1
    have a := observe (sub (hu 0))
    have b := ih (finite_product (fun i : Fin k => u i.succ)
      (fun i => hu _) (Nat.le_of_succ_le_succ hk))
    simpa [Fin.prod_univ_succ,mul_comm] using multiply b a

theorem cutoff (low : power (v '' (A : Set I)) (t+1) ≤ power (Set.range v) t) (d : ℕ) :
    profile v Finsupp.degree A d ≤ finrank K (power (v '' (A : Set I)) t) := by
  induction d with
  | zero =>
    rw [← unit_space]
    exact (profile_le ..).trans (Submodule.finrank_mono (mono (Subset.refl _) (Nat.zero_le _)))
  | succ n ih =>
    by_cases h : t ≤ n
    · have sub : space v Finsupp.degree A (n+1) ≤ cheaper v Finsupp.degree (n+1) := by
        rw [succ,unit_all,unit_space]
        exact iterate (Set.image_subset_range _ _) low h
      rw [profile,sum_range_succ,gain,sup_eq_right.mpr sub,Nat.sub_self,add_zero]
      exact ih
    rw [← unit_space]
    exact (profile_le ..).trans (Submodule.finrank_mono (mono (Subset.refl _) (by omega)))

theorem cover_cutoff {T : B → Finset I} (v : I → X → K) (d : ℕ) (t : B → ℕ)
    (pos : 0 < r) (many : ∀ i, ∃ U : Finset B, #U = r ∧ ∀ b ∈ U, i ∈ T b)
    (low : ∀ b, power (v '' (T b : Set I)) (t b+1) ≤ power (Set.range v) (t b)) :
    finrank K (power (Set.range v) d) ^ r ≤
      ∏ b, finrank K (power (v '' (T b : Set I)) (t b)) :=
  (observation_cover v d pos many).trans (prod_le_prod' fun b _ => cutoff (low b) d)

end Mettapedia.Combinatorics.WitnessRigidity.Graded
