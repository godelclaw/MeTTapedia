import Mathlib.Order.Fin.Tuple
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingRecode

/-!
# Exact cost of independent repetition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ}

def repeatMap (n : ℕ) (d : X → Y) (x : Fin n → X) : Fin n → Y := d ∘ x

omit [Preorder Y] in
theorem mass_empty (d : X → Y) (Q : (Fin 0 → Y) → Prop) :
    mass (repeatMap 0 d) Q = if Q Fin.elim0 then 1 else 0 := by
  have he (x : Fin 0 → X) : repeatMap 0 d x = Fin.elim0 := Subsingleton.elim _ _
  rw [mass_sum]
  simp only [he,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,pow_zero,one_mul]

omit [Fintype X] in
theorem repeat_cons (d : X → Y) (n : ℕ) (x : X × (Fin n → X)) :
    repeatMap (n+1) d (Fin.consEquiv (fun _ => X) x) =
      Fin.consOrderIso (fun _ => Y) (Prod.map d (repeatMap n d) x) := by
  ext i
  cases i using Fin.cases <;>
    simp [repeatMap,Fin.consOrderIso,Fin.consEquiv]

theorem ExactFactor.power (h : ExactFactor d s p q) (n : ℕ) :
    ExactFactor (repeatMap n d) (repeatMap n s) (p^n) (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨by decide,fun Q _ => ?_,fun _ => True,fun _ _ _ _ => trivial,?_⟩
    · rw [mass_empty,mass_empty]
    · simp [mass_empty]
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (h.product ih).recode (Fin.consEquiv (fun _ => X)) (Fin.consEquiv (fun _ => Z))
      (Fin.consOrderIso (fun _ => Y)) (repeat_cons d n) (repeat_cons s n)

theorem Thresholds.power (h : Thresholds d s) (n : ℕ) :
    Thresholds (repeatMap n d) (repeatMap n s) := by
  induction n with
  | zero =>
    rw [thresholds_iff]
    intro t
    rw [mass_empty,mass_empty]
  | succ n ih =>
    exact (h.product ih).recode (Fin.consEquiv (fun _ => X)) (Fin.consEquiv (fun _ => Z))
      (Fin.consOrderIso (fun _ => Y)) (repeat_cons d n) (repeat_cons s n)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
