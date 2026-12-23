import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceExact

/-!
# Closed form for the discrepancy in existence of a verified completion
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
open CompletionMoment
def yes := JointTest.bit (fun n : ℕ => 0 < n)

theorem recode {Z : Type*} (U : Z → W → Prop) : accepted U = yes ∘ weak U := by
  ext z
  simp [yes,accepted,JointTest.bit,accepts]

theorem nat_inj (s : Finset ℕ) : Set.InjOn (Nat.cast : ℕ → ℝ) s :=
  Nat.cast_injective.injOn

theorem acceptance {s : Finset ℕ} (hs : s.card = k + 2) :
    remainder s Nat.cast yes =
      -(if 0 ∈ s then coef s Nat.cast 0 else 0) / norm s Nat.cast := by
  have he (i : ℕ) : coef s Nat.cast i * yes i =
      coef s Nat.cast i - if i = 0 then coef s Nat.cast i else 0 := by
    by_cases h : i = 0
    · simp [yes,JointTest.bit,h]
    simp [yes,JointTest.bit,h,Nat.pos_of_ne_zero h]
  rw [remainder]
  simp_rw [he]
  rw [sum_sub_distrib,balanced (nat_inj s) hs]
  simp

theorem acceptance_ne {s : Finset ℕ} (hs : s.card = k + 2) (hz : 0 ∈ s) :
    remainder s Nat.cast yes ≠ 0 := by
  rw [acceptance hs,ite_eq_left hz]
  exact div_ne_zero (neg_ne_zero.mpr (regular (nat_inj s) hz))
    (positive (nat_inj s) ⟨0,hz⟩).ne'

theorem existence_gap (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    {s : Finset ℕ} (hs : Within s p q (weak V ∘ f) (weak V ∘ g))
    (hc : s.card = k + 2) (hz : 0 ∈ s) :
    |contrast p q f g (accepted V)| =
      2 * (|coef s Nat.cast 0| / norm s Nat.cast) *
        gap p q (weak V ∘ f) (weak V ∘ g) := by
  rw [recode]
  have hh := exact_relative (nat_inj s) hc hp hq hs (moments hp hq h ht hn) yes
  rw [acceptance hc,ite_eq_left hz,abs_div,abs_neg,
    abs_of_pos (positive (nat_inj s) ⟨0,hz⟩)] at hh
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
