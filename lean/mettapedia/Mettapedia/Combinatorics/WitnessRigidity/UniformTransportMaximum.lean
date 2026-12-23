import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportGrid

/-!
# Unit prices and the lost benefit from making one decision
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

def penalty (d e : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) := excess (d+e) d e p q

def UnitPrice (d : X → Y → ℝ) : Prop := ∀ x y, 0 ≤ d x y ∧ d x y ≤ 1

variable {p : X → ℝ} {q : Y → ℝ} {d e : X → Y → ℝ}

theorem penalty_nonneg (hp : Law p) (hq : Law q) (d e : X → Y → ℝ) :
    0 ≤ penalty d e p q := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (d+e)
  rw [penalty,excess,← he,cost_plus]
  linarith [value_le hp hq hπ d,value_le hp hq hπ e]

theorem unit_le (hp : Law p) (hq : Law q) (he : UnitPrice e) (d : X → Y → ℝ) :
    value p q (d+e) ≤ value p q d + 1 := by
  obtain ⟨π,hπ,hc⟩ := attained hp hq d
  apply le_trans (value_le hp hq hπ _)
  rw [cost_plus,hc]
  apply add_le_add_right
  exact (mean_mono hπ.nn (g := fun _ => 1) (fun z => (he z.1 z.2).2)).trans
    (mean_const (hπ.law hp) 1).le

theorem upper (hp : Law p) (hq : Law q) (hd : UnitPrice d) (he : UnitPrice e) :
    penalty d e p q ≤ 1 - max (value p q d) (value p q e) := by
  rw [penalty,excess,le_sub_comm,max_le_iff]
  have hl := unit_le hp hq hd e
  rw [add_comm e d] at hl
  constructor <;> linarith [unit_le hp hq he d]

theorem ceiling (hp : Law p) (hq : Law q) (hd : UnitPrice d) (he : UnitPrice e) :
    penalty d e p q ≤ 1 :=
  (upper hp hq hd he).trans (sub_le_self _
    (le_max_of_le_left (value_nn hp hq (fun x y => (hd x y).1))))

theorem full_iff (hp : Law p) (hq : Law q) (hd : UnitPrice d) (he : UnitPrice e) :
    penalty d e p q = 1 ↔
      value p q d = 0 ∧ value p q e = 0 ∧ value p q (d+e) = 1 := by
  constructor
  · intro h
    have hu := upper hp hq hd he
    rw [h,le_sub_comm,max_le_iff,sub_self] at hu
    have hd' := le_antisymm hu.1 (value_nn hp hq (fun x y => (hd x y).1))
    have he' := le_antisymm hu.2 (value_nn hp hq (fun x y => (he x y).1))
    exact ⟨hd',he',by simpa [penalty,excess,hd',he'] using h⟩
  rintro ⟨hd',he',ha⟩
  simp [penalty,excess,hd',he',ha]

theorem zero_iff (hp : Law p) (hq : Law q) (d e : X → Y → ℝ) :
    penalty d e p q = 0 ↔
      ∃ π, Joint p q π ∧ Best p q π d ∧ Best p q π e := by
  constructor
  · intro h
    obtain ⟨π,hπ,he⟩ := attained hp hq (d+e)
    rw [penalty,excess,← he,cost_plus] at h
    refine ⟨π,hπ,?_,?_⟩
    · intro ρ hρ
      linarith [value_le hp hq hπ e,value_le hp hq hρ d]
    intro ρ hρ
    linarith [value_le hp hq hπ d,value_le hp hq hρ e]
  rintro ⟨π,hπ,h₁,h₂⟩
  apply le_antisymm _ (penalty_nonneg hp hq d e)
  rw [penalty,excess,h₁.value_eq hπ,h₂.value_eq hπ]
  have hh := value_le hp hq hπ (d+e)
  rw [cost_plus] at hh
  linarith


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
