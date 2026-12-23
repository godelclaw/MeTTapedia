import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentExtract
import Mathlib.LinearAlgebra.Lagrange

/-!
# A polynomial prices covers of all orders up to its degree
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}

variable {Z : Type*}

theorem linear {B : Type*} (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z)
    (s : Finset B) (c : B → ℝ) (u : B → Z → ℝ) :
    contrast p q f g (fun z => ∑ i ∈ s, c i * u i z) =
      ∑ i ∈ s, c i * contrast p q f g (u i) := by
  simp only [by_record,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by ring

theorem formula (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (P : Polynomial ℝ) :
    contrast p q f g (fun z => P.eval (amount w z)) =
      ∑ i ∈ range (P.natDegree + 1), P.coeff i *
        contrast p q f g (fun z => covers t w z (Fin i)) := by
  have he (z) := Polynomial.eval_eq_sum_range (p := P) (amount w z)
  simp_rw [he]
  rw [linear p q f g _ _ (fun i z => amount w z ^ i)]
  exact sum_congr rfl fun i _ => congrArg (P.coeff i * ·) (moment hp hq h ht i)

theorem polynomial (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (P : Polynomial ℝ) (he : contrast p q f g (fun z => P.eval (amount w z)) ≠ 0) :
    Exposes p q f g t w P.natDegree := by
  rw [formula hp hq h ht] at he
  obtain ⟨i,hi,hh⟩ := exists_ne_zero_of_sum_ne_zero he
  have hn := right_ne_zero_of_mul hh
  rw [← moment hp hq h ht] at hn
  exact (exposed hp hq h ht hn).mono (Nat.le_of_lt_succ (mem_range.mp hi))

theorem no_cover (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (hs : ¬ Exposes p q f g t w k) (P : Polynomial ℝ) (hd : P.natDegree ≤ k) :
    mean p (fun x => P.eval (amount w (f x))) = mean q (fun y => P.eval (amount w (g y))) := by
  apply sub_eq_zero.mp
  by_contra hn
  exact hs ((polynomial hp hq h ht P hn).mono hd)

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
