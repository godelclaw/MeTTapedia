import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceTrace

/-!
# With exactly two extra nodes every contrast is a multiple of the same signed law
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → A} {g : Y → A}
open CompletionMoment
def signs (s : Finset A) (v : A → ℝ) (i : A) := direction (coef s v i)

theorem proportional (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hw : Within s p q f g) (hm : Agree k p q f g v) (u : A → ℝ) :
    contrast p q f g u = remainder s v u * contrast p q f g (signs s v) := by
  obtain ⟨P,hP,he⟩ := shifted hv hs u
  have hh : contrast p q f g (targets s v u) = 0 :=
    (test_congr (fun a ha => (he a (hw a ha)).symm)).trans (hm P hP)
  rw [by_record] at hh
  have hh' (i) : (mass p f i - mass q g i) * targets s v u i =
      (mass p f i - mass q g i) * u i -
      remainder s v u * ((mass p f i - mass q g i) * signs s v i) := by
    unfold targets signs; ring
  simp_rw [hh'] at hh
  rw [sum_sub_distrib,← mul_sum,sub_eq_zero] at hh
  rw [by_record,by_record,hh]

theorem atom (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hw : Within s p q f g) (hm : Agree k p q f g v) {a : A} (ha : a ∈ s) :
    mass p f a - mass q g a =
      coef s v a / norm s v * contrast p q f g (signs s v) := by
  have hh := proportional hv hs hw hm (JointTest.bit (· = a))
  have hr : remainder s v (JointTest.bit (· = a)) = coef s v a / norm s v := by
    simp [remainder,JointTest.bit,mul_ite,ha]
  rw [hr] at hh
  rw [mass_event,mass_event]
  exact hh

theorem all_changed (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hw : Within s p q f g) (hm : Agree k p q f g v)
    (hd : contrast p q f g u ≠ 0) {a : A} (ha : a ∈ s) : mass p f a ≠ mass q g a := by
  rw [proportional hv hs hw hm u] at hd
  refine sub_ne_zero.mp ?_
  rw [atom hv hs hw hm ha]
  exact mul_ne_zero (div_ne_zero (regular hv ha) (positive hv ⟨a,ha⟩).ne')
    (right_ne_zero_of_mul hd)

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
