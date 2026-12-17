import Mettapedia.Combinatorics.WitnessRigidity.InterpolationProduct

/-!
# Lifting a one-block equality condition

Assume every optimal single prediction takes values in a designated
set. If agreement on such predictions determines membership of a
reader in any pair of values, then every optimal simultaneous system
also takes its values in those sets, everywhere.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

namespace Interpolation

section
variable {U Y : Type*} [Fintype U] [Nonempty U] {t : U → Y} {a v : Y}

theorem split_half (cells : ∀ c, (𝔼 u, hit (t u = c)) ≤ 1/2)
    (pair : ∀ u, t u = a ∨ t u = v) (c : Y) (hc : c = a ∨ c = v) :
    (𝔼 u, hit (t u = c)) = 1/2 := by
  have le : (𝔼 _u : U, (1 : ℝ)) ≤ 𝔼 u, (hit (t u = a) + hit (t u = v)) := by
    refine expect_le_expect fun u _ => ?_
    rcases pair u with h|h
    · rw [hit_true h]; exact le_add_of_nonneg_right (hit_nonneg _)
    rw [hit_true h]; exact le_add_of_nonneg_left (hit_nonneg _)
  rw [Fintype.expect_const,expect_add_distrib] at le
  have ha := cells a
  have hv := cells v
  rcases hc with rfl|rfl <;> linarith

omit [Nonempty U] in
theorem one_half (cells : ∀ c, (𝔼 u, hit (t u = c)) ≤ 1/2)
    {k : ℝ} (pos : 0 < k) {s : U → ℝ} (cap : ∀ u, s u ≤ k) (eq : (𝔼 u, s u) = k/2)
    (only : ∀ u, t u ≠ a → s u = 0) : (𝔼 u, hit (t u = a)) = 1/2 := by
  have le : (𝔼 u, s u) ≤ 𝔼 u, hit (t u = a) * k := by
    refine expect_le_expect fun u _ => ?_
    by_cases h : t u = a
    · simpa [h] using cap u
    simp [h,only u h]
  rw [eq,← expect_mul] at le
  exact (cells a).antisymm (le_of_mul_le_mul_right (by linarith) pos)
end

variable {B K : Type*} [Field K] [Fintype B] [DecidableEq B]
  {X : B → Type*} {V : (i : B) → Submodule K (X i → K)}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {f : ∀ i, X i → K} {R : B → Rule V} {S : Finset B} {b : B}

def Two (V : (i : B) → Submodule K (X i → K)) (f : ∀ i, X i → K) (D : B → Set K) :=
  ∀ (T : Finset B) (P : B → Rule V), (∀ i ∈ T, ∀ x, (P i).eval x ∈ D i) →
    ∀ (q : Rule V) (a c : K), (∀ x, correct f P T x → q.eval x = a ∨ q.eval x = c) →
      ∀ x, q.eval x = a ∨ q.eval x = c

def Safe (V : (i : B) → Submodule K (X i → K)) (f : ∀ i, X i → K) (D : B → Set K) :=
  ∀ i, ∀ g ∈ V i, ∀ c : K, (𝔼 u, hit (f i u - g u = c)) = 1/2 → ∀ u, g u + c ∈ D i

theorem signal_mass (bound : Single V f (fun _ => 1/2))
    (eq : prob f R S = (1/2 : ℝ)^#S) (hb : b ∈ S) {u : X b}
    (pairs : ∀ v, key f R b u ≠ key f R b v → ∀ y,
      ((R b).rest b).eval y = key f R b u ∨ ((R b).rest b).eval y = key f R b v)
    (x : ∀ i, X i) :
    (𝔼 w, hit (key f R b w = ((R b).rest b).eval x)) = 1/2 := by
  have cells : ∀ c, (𝔼 w, hit (key f R b w = c)) ≤ 1/2 := bound b _ ((R b).term b).property
  by_cases flat : ∀ y, ((R b).rest b).eval y = key f R b u
  · rw [flat]
    refine one_half cells (k := (1/2 : ℝ)^#(S.erase b)) (by positivity)
      (s := slice f R S b) (fun w => (one_point S R b w).trans (half_bound bound _ _)) ?_ ?_
    · rw [sliced,eq,← card_erase_add_one hb,pow_succ]; ring
    intro w ne
    have no (y) : ¬correct f R S (Function.update y b w) :=
      fun h => ne ((signal hb h).symm.trans (flat y))
    simp [slice,no]
  push Not at flat
  obtain ⟨y,diff⟩ := flat
  have range (v) : key f R b v = key f R b u ∨ key f R b v = ((R b).rest b).eval y := by
    by_cases e : key f R b u = key f R b v
    · exact Or.inl e.symm
    exact Or.inr ((pairs v e y).resolve_left diff).symm
  apply split_half cells range
  by_contra! no
  have none (v) : key f R b v = key f R b u := by
    by_contra ne
    exact no.2 (((pairs v (Ne.symm ne) x).resolve_left no.1).trans ((range v).resolve_left ne))
  have bad := cells (key f R b u)
  simp_rw [fun v => hit_true (none v),Fintype.expect_const] at bad
  norm_num at bad

theorem optimal_range {D : B → Set K} (bound : Single V f (fun _ => 1/2))
    (single : Safe V f D) (closure : Two V f D) (eq : prob f R S = (1/2 : ℝ)^#S) :
    ∀ b ∈ S, ∀ x, (R b).eval x ∈ D b := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    intro b hb x
    obtain ⟨u,top⟩ := Finite.exists_max (slice f R S b)
    have pairs (v) (ne : key f R b u ≠ key f R b v) : ∀ y,
        ((R b).rest b).eval y = key f R b u ∨ ((R b).rest b).eval y = key f R b v := by
      obtain ⟨e,good⟩ := saturation bound eq hb top ne
      exact closure _ _ (ih _ (erase_ssubset hb) e) _ _ _ good
    have m := signal_mass bound eq hb pairs x
    have ok := single b _ ((R b).term b).property _ m (x b)
    have e := (R b).separate b x (x b)
    rw [Function.update_eq_self,add_comm] at e
    rw [e]
    exact ok

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
