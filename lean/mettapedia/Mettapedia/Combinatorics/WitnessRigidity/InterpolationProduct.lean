import Mettapedia.Combinatorics.WitnessRigidity.InterpolationPair

/-!
# An exact direct product law for block-additive prediction

Each block has its own arbitrary linear space of scalar observations
over the same field. Every response may use the sum of one observation
from every block and a free offset. If the single-block optima are at
least half, multiplying them gives the optimum for simultaneous answers.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

namespace Interpolation

variable {B K : Type*} [Field K] [Fintype B] [DecidableEq B]
  {X : B → Type*} {V : (i : B) → Submodule K (X i → K)}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {f : ∀ i, X i → K} {R : B → Rule V} {S : Finset B} {b : B}

def Single (V : (i : B) → Submodule K (X i → K)) (f : ∀ i, X i → K) (p : B → ℝ) :=
  ∀ i, ∀ g ∈ V i, ∀ c : K, (𝔼 u, hit (f i u - g u = c)) ≤ p i

omit [∀ i, Nonempty (X i)] in
theorem one_point (S : Finset B) (R : B → Rule V) (b : B) (u : X b) :
    slice f R S b u ≤ prob f (interpolate f R b u u) (S.erase b) := by
  refine expect_le_expect fun x _ => ?_
  by_cases h : correct f R S (Function.update x b u)
  · have yes : correct f (interpolate f R b u u) (S.erase b) x := by
      intro i hi
      obtain ⟨diff,m⟩ := mem_erase.mp hi
      have eq := h i m
      rw [Function.update_of_ne diff,Rule.separate] at eq
      rw [eq,interpolate,Rule.adjust_eval]
      simp
    rw [hit_true h,hit_true yes]
  rw [hit_false h]
  exact hit_nonneg _

theorem product_bound {p : B → ℝ} (low : ∀ i, 1/2 ≤ p i) (high : ∀ i, p i ≤ 1)
    (bound : Single V f p) (S : Finset B) (R : B → Rule V) :
    prob f R S ≤ ∏ i ∈ S, p i := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|⟨b,hb⟩
    · simp [prob,z,correct]
    rw [← sliced _ _ _ b,← mul_prod_erase _ p hb]
    have short := ih (S.erase b) (erase_ssubset hb)
    refine average (key f R b) _ (low b) (high b)
      (bound b _ (R b |>.term b).property) (fun u => (one_point S R b u).trans (short _)) ?_
    exact fun _ _ ne => (combined hb ne).trans (short _)

theorem half_bound (bound : Single V f (fun _ => 1/2)) (S : Finset B) (R : B → Rule V) :
    prob f R S ≤ (1/2 : ℝ)^#S := by
  simpa only [prod_const] using product_bound (fun _ => le_rfl) (fun _ => by norm_num) bound S R

theorem saturation (bound : Single V f (fun _ => 1/2))
    (eq : prob f R S = (1/2 : ℝ)^#S) (hb : b ∈ S) {u v : X b}
    (top : ∀ w, slice f R S b w ≤ slice f R S b u) (ne : key f R b u ≠ key f R b v) :
    prob f (interpolate f R b u v) (S.erase b) = (1/2 : ℝ)^#(S.erase b) ∧
    ∀ x, correct f (interpolate f R b u v) (S.erase b) x →
      ((R b).rest b).eval x = key f R b u ∨ ((R b).rest b).eval x = key f R b v := by
  have pair (w y : X b) (hne : key f R b w ≠ key f R b y) :
      slice f R S b w + slice f R S b y ≤ (1/2 : ℝ)^#(S.erase b) :=
    (combined hb hne).trans (half_bound bound _ _)
  have both := tight (key f R b) (slice f R S b)
    (bound b _ ((R b).term b).property) pair
    (by rw [sliced,eq,← card_erase_add_one hb,pow_succ]; ring) top v ne.symm
  have cap := half_bound bound (S.erase b) (interpolate f R b u v)
  have e := cap.antisymm (both.ge.trans (combined hb ne))
  exact ⟨e,selected hb ne (both.trans e.symm)⟩

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
