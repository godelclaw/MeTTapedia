import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportTransfer

/-!
# The price of committing to a single coupling

A price is paid once per draw. A decision after revelation can optimize
the plan for each price separately.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y I : Type*} [Fintype X] [Fintype Y]

def value (p : X → ℝ) (q : Y → ℝ) (d : X → Y → ℝ) :=
  sInf {c | ∃ π, Joint p q π ∧ cost π d = c}

variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {d e : X → Y → ℝ}

theorem Best.value_eq (h : Best p q π d) (hj : Joint p q π) :
    value p q d = cost π d :=
  IsLeast.csInf_eq ⟨⟨π,hj,rfl⟩,by rintro _ ⟨ρ,hρ,rfl⟩; exact h ρ hρ⟩

theorem attained (hp : Law p) (hq : Law q) (d : X → Y → ℝ) :
    ∃ π, Joint p q π ∧ cost π d = value p q d := by
  obtain ⟨π,hj,h⟩ := attains hp hq d
  exact ⟨π,hj,(h.value_eq hj).symm⟩

theorem value_le (hp : Law p) (hq : Law q) (hj : Joint p q π) (d : X → Y → ℝ) :
    value p q d ≤ cost π d := by
  obtain ⟨ρ,hρ,hb⟩ := attains hp hq d
  rw [hb.value_eq hρ]
  exact hb π hj

theorem value_mono (hp : Law p) (hq : Law q) (h : ∀ x y, d x y ≤ e x y) :
    value p q d ≤ value p q e := by
  obtain ⟨π,hj,he⟩ := attained hp hq e
  rw [← he]
  exact (value_le hp hq hj d).trans (mean_mono hj.nn fun z => h z.1 z.2)

theorem value_nn (hp : Law p) (hq : Law q) (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ value p q d := by
  obtain ⟨π,hj,he⟩ := attained hp hq d
  rw [← he]
  exact sum_nonneg fun z _ => mul_nonneg (hj.nn _) (hd _ _)

theorem value_scale (hp : Law p) (hq : Law q) {a : ℝ} (ha : 0 ≤ a) (d : X → Y → ℝ) :
    value p q (a • d) = a * value p q d := by
  obtain ⟨π,hj,hb⟩ := attains hp hq d
  have he (ρ : X × Y → ℝ) : cost ρ (a • d) = a * cost ρ d :=
    mean_scale ρ (Function.uncurry d) a
  have hb' : Best p q π (a • d) := by
    intro ρ hρ
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hb ρ hρ) ha
  rw [hb'.value_eq hj,hb.value_eq hj,he]

theorem cost_plus (π : X × Y → ℝ) (d e : X → Y → ℝ) :
    cost π (d+e) = cost π d + cost π e :=
  mean_add π (Function.uncurry d) (Function.uncurry e)

def total (d : I → X → Y → ℝ) (s : Finset I) (w : I → ℝ) (x : X) (y : Y) :=
  ∑ i ∈ s, w i * d i x y

theorem cost_total (π : X × Y → ℝ) (d : I → X → Y → ℝ) (s : Finset I) (w : I → ℝ) :
    cost π (total d s w) = ∑ i ∈ s, w i * cost π (d i) := by
  simp only [cost,mean,Function.uncurry,mul_sum,total]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => mul_left_comm _ _ _

def gap (p : X → ℝ) (q : Y → ℝ) (d : I → X → Y → ℝ) (s : Finset I) (w : I → ℝ) :=
  value p q (total d s w) - ∑ i ∈ s, w i * value p q (d i)

theorem gap_nn (hp : Law p) (hq : Law q) (d : I → X → Y → ℝ)
    {s : Finset I} {w : I → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ gap p q d s w := by
  obtain ⟨π,hj,he⟩ := attained hp hq (total d s w)
  rw [gap,← he,cost_total,sub_nonneg]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (value_le hp hq hj _) (hw i hi)


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
