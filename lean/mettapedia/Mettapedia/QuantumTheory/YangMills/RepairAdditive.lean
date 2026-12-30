import Mettapedia.QuantumTheory.YangMills.RepairLinearization

/-!
# Additive transport modulo gradients on centered cells

Drop the two connectors only after forming the additive model.
Their contribution is a coarse gradient, also for a nonzero
fine gradient inherited from an earlier step. The discrepancy
remains the one computed using both connectors.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock
open WilsonPathDispersion (Letter)
open WilsonCenteredPaths (average)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Difference by a single-valued gradient, including across seams. -/
def Related (e : Axis → X) (A B : Field X Color) : Prop :=
  ∃ h : X → Color, ∀ x i, A (x,i) = B (x,i) + h x - h (x + e i)

theorem Related.refl (e : Axis → X) (A : Field X Color) : Related e A A :=
  ⟨0,fun _ _ => by simp⟩

theorem Related.curls {e : Axis → X} {A B : Field X Color} (h : Related e A B)
    (x : X) (i j : Axis) :
    curl e A x (i,false) (j,false) = curl e B x (i,false) (j,false) := by
  obtain ⟨r,hr⟩ := h
  simp only [curl,addRead,delta,Bool.false_eq_true,ite_false,hr,add_right_comm x (e j) (e i)]
  abel

variable (B : Block X Y)

def centered (A : Field Y Color) : Field X Color :=
  fun l => addMean B.fine B.k A (B.anchor l.1) (l.2,false)

def translated (A : Field Y Color) : Field X Color :=
  fun l => average B.k fun p =>
    walk B.fine A (B.anchor l.1 + lengthVec B.fine (connector p)) (cross B.k (l.2,false))

def carry (A : Field Y Color) (h : Y → Color) (x : X) :=
  average B.k fun p =>
    walk B.fine A (B.anchor x) (connector p) + h (B.anchor x + lengthVec B.fine (connector p))

theorem straight_gradient (e : Axis → Y) {A C : Field Y Color} {h : Y → Color}
    (hh : ∀ x i, A (x,i) = C (x,i) + h x - h (x + e i))
    (i : Axis) (m : ℕ) (x : Y) :
    walk e A x (List.replicate m (i,false)) =
      walk e C x (List.replicate m (i,false)) + h x - h (x + m • e i) := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    rw [List.replicate_succ,walk,walk,ih]
    simp only [addRead,delta,Bool.false_eq_true,ite_false,hh,add_smul,one_smul,
      ← add_assoc,add_right_comm x (e i)]
    abel

theorem propagate {A C : Field Y Color} (ha : Related B.fine A C) (V : Field X Color) :
    Related B.coarse V (translated B C + (V - centered B A)) := by
  obtain ⟨h,hh⟩ := ha
  refine ⟨carry B A h,fun x i => ?_⟩
  have he : centered B A (x,i) = translated B C (x,i) +
      carry B A h x - carry B A h (x+B.coarse i) := by
    simp only [centered,translated,carry,addMean,average,← smul_add,← smul_sub,
      ← sum_add_distrib,← sum_sub_distrib]
    apply congrArg
    refine sum_congr rfl fun p _ => ?_
    rw [addPath,cross,straight_gradient _ hh,B.step]
    simp only [vector,delta,Bool.false_eq_true,ite_false,add_right_comm (B.anchor x)
      (lengthVec B.fine (connector p))]
    abel
  rw [Pi.add_apply,Pi.sub_apply,he]
  abel

/-- The order on the two connectors is still shared, but it does
not appear in the translated open crossing. -/
theorem tile_mean (A : Field Y Color) (x : X) (i : Axis) :
    translated B A (x,i) = (#(tile B.k) : ℝ)⁻¹ • ∑ z ∈ tile B.k,
      walk B.fine A (B.anchor x + ∑ j, z j • B.fine j) (cross B.k (i,false)) := by
  simp only [translated,average,paths,card_product,sum_product,connector_vector,sum_const,
    card_univ,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,smul_smul,Nat.cast_mul]
  have h : (0:ℝ) < Fintype.card Rank := by positivity
  rw [mul_inv, mul_assoc,inv_mul_cancel₀ h.ne',mul_one]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
