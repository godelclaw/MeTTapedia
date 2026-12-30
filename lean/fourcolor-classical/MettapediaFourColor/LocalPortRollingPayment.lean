import MettapediaFourColor.LocalPortRollingAway

/-!
# Comparing strip growth and branching without logarithms
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}

variable {A : Finset G.Dart} {useStrips : Bool} {x h : W} {t : ℕ}

/-- Each credit pays for one eleventh of a binary branch.
The strict inequality survives concatenation. -/
def Credit (k : ℕ) (d : ℚ) := 0 ≤ d ∧ d ^ 11 * 2 ^ k < 1

theorem Credit.join {i j : ℚ} (l : Credit n i) (r : Credit t j) :
    Credit (n + t) (i * j) := by
  refine ⟨mul_nonneg l.1 r.1,?_⟩
  rw [mul_pow,pow_add,mul_mul_mul_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg r.1 _) (by positivity)) l.2.le).trans_lt r.2

theorem Credit.pay {d : ℚ} (l : Credit n d) (budget : 11 * t ≤ n) :
    d * 2 ^ t < 1 := by
  have cmp : (d * 2 ^ t) ^ 11 < 1 := by
    rw [mul_pow,← pow_mul (2 : ℚ), mul_comm t]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) budget)
      (pow_nonneg l.1 11)).trans_lt l.2
  exact lt_of_not_ge (fun ge => cmp.not_ge (one_le_pow₀ ge))

theorem strip_credit (pos : 0 < n) :
    Credit (2 * n) ((52 / 59 : ℚ)^n) := by
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm n,pow_mul,pow_mul,← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- In an arbitrary walk these comparisons may be interleaved freely.
A send uses one of two opposite spokes of a seven with three consecutive
fives. A bend can carry part of the same increase through a six. -/
inductive Walk (R : Data G) (S : W → Prop) (useStrips : Bool) :
    G.Dart → G.Dart → ℕ → Prop
  | send {e a : G.Dart} (s : Moment.Opposite.Send R S e a) : Walk R S useStrips e a 12
  | bend {e a : G.Dart} (s : Moment.Opposite.Step R S e a) : Walk R S useStrips e a 3
  | strip {e a : G.Dart} {n : ℕ} (on : useStrips = true) (s : Strip G S e a n) :
      Walk R S useStrips e a (2 * n)
  | before {e a b : G.Dart} {n : ℕ} (s : Lead R S e a) (w : Walk R S useStrips a b n) :
      Walk R S useStrips e b n
  | after {e a b : G.Dart} {n : ℕ} (w : Walk R S useStrips e a n) (s : Lead R S a b) :
      Walk R S useStrips e b n
  | join {e a b : G.Dart} {m n : ℕ} (l : Walk R S useStrips e a m)
      (r : Walk R S useStrips a b n) : Walk R S useStrips e b (m + n)

theorem Walk.back {i : ℚ} (w : Walk R S useStrips e a n) (tree : Tree R S A useStrips a i) :
    ∃ d : ℚ, Credit n d ∧ Tree R S A useStrips e (d * i) := by
  induction w generalizing i with
  | send s =>
    refine ⟨4 / 9,by norm_num [Credit],?_⟩
    rw [div_mul_eq_mul_div]
    exact .send s tree
  | bend s =>
    refine ⟨4 / 5,by norm_num [Credit],?_⟩
    rw [div_mul_eq_mul_div]
    exact .bend s tree
  | strip on s => exact ⟨_,strip_credit (by cases s; omega),.stretch on s tree⟩
  | before s _ ih =>
    obtain ⟨d,p,r⟩ := ih tree
    exact ⟨d,p,.via s r⟩
  | after _ s ih => exact ih (.via s tree)
  | join _ _ l r =>
    obtain ⟨d,p,f⟩ := r tree
    obtain ⟨j,q,g⟩ := l f
    exact ⟨_,q.join p,by rwa [mul_assoc]⟩

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
