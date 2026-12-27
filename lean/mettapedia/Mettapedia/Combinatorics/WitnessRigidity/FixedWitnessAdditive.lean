import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessIndependent

/-!
# Exact composition of the cost of committing before the continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

variable {V Y : Type*} {S : V → Y → Prop} {q : V → Y → ℝ}
  {a : V} {e : Finset V} {y : Y} {δ : ℝ}

theorem Intersection.split (h : Intersection (pair R S) (tensor p q) (w,a) (d ×ˢ e) ε)
    (left : ∃ x, R w x) (right : ∃ y, S a y) (hw : w ∈ d) (ha : a ∈ e) :
    ∃ r : ℝ, Intersection R p w d r ∧ Intersection S q a e (ε-r) := by
  have one : Intersection R p w d ε := by
    apply Intersection.closed
    intro t gt
    by_contra no
    have neg : ¬ Intersection S q a e (ε-t) := fun b => by linarith [b.nonneg right ha]
    exact fail_product no neg (by simpa using h)
  obtain ⟨r,ok,least⟩ := one.minimum left hw
  refine ⟨r,ok,Intersection.closed (fun t gt => ?_)⟩
  by_contra no
  have low : ¬ Intersection R p w d (ε-t) := fun b => by
    have l : r ≤ ε-t := least b
    linarith
  exact fail_product low no (by simpa using h)

theorem intersection_product_iff (left : ∃ x, R w x) (right : ∃ y, S a y)
    (hw : w ∈ d) (ha : a ∈ e) :
    Intersection (pair R S) (tensor p q) (w,a) (d ×ˢ e) ε ↔
      ∃ r : ℝ, Intersection R p w d r ∧ Intersection S q a e (ε-r) := by
  refine ⟨fun h => h.split left right hw ha,?_⟩
  rintro ⟨r,h,k⟩
  simpa using h.product k left right

/-- All available pairs of alternatives may be used, including a change
to just one component. The offsets on pairs can be completely arbitrary. -/
theorem uniform_product_iff (left : ∃ x, R w x) (right : ∃ y, S a y)
    (hw : w ∈ d) (ha : a ∈ e) (nn : 0 ≤ ε) :
    Uniform (pair R S) (tensor p q) (w,a) ((d ×ˢ e).erase (w,a)) ε ↔
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ ε ∧ Uniform R p w (d.erase w) r ∧
        Uniform S q a (e.erase a) (ε-r) := by
  have live : ∃ z, pair R S (w,a) z :=
    ⟨(left.choose,right.choose),left.choose_spec,right.choose_spec⟩
  have start := remove_self (p := tensor p q) (ε := ε) live
    (show (w,a) ∈ d ×ˢ e from mem_product.mpr ⟨hw,ha⟩)
  rw [and_iff_right nn] at start
  rw [← start,
    intersection_product_iff left right hw ha]
  simp only [remove_self left hw,remove_self right ha,sub_nonneg]
  exact exists_congr fun _ => by tauto

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
