import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDefect

/-!
# Polynomial filter cost or a quantitative exponential lower bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable [Fintype X]

theorem restrict_cost [Fintype Y] (e : Y → X) (hi : Function.Injective e)
    (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :
    cost (fun x y => R (e x) (e y)) (fun x y => c (e x) (e y)) n ≤ cost R c n := by
  obtain ⟨f,hf⟩ := realize (Dangerous R c (Fin n))
  have hg : Proper (Dangerous (fun x y => R (e x) (e y)) (fun x y => c (e x) (e y)) (Fin n))
      (fun x => f (e ∘ x)) := by
    intro x y he hh
    have hu : e ∘ x = e ∘ y := hf _ _ he hh
    exact funext fun i => hi (congrFun hu i)
  simpa [cost] using upper hg

theorem Cycle.packing (C : Cycle R) (hR : ∀ i, R i i) (hc : Normal c)
    (hn : C.weight c ≤ 0) (n : ℕ) : alpha R c n ≤ (Fintype.card X - 1)^n :=
  C.defect (j := Subtype.val) Subtype.val_injective hR C.edge hc hn n

theorem Cycle.filters (C : Cycle R) (hR : ∀ i, R i i) (hc : Normal c)
    (hn : C.weight c ≤ 0) (n : ℕ) : C.nodes.card^n ≤ cost R c n * (C.nodes.card - 1)^n := by
  let T (a b : ↥C.nodes) := R a b
  let p (a b : ↥C.nodes) := c a b
  have ha := C.defect (j := id) (T := T) (p := p) Function.injective_id
    (fun _ => hR _) C.edge (fun _ => hc _) hn n
  have hb : cost T p n ≤ cost R c n := restrict_cost Subtype.val Subtype.val_injective R c n
  simpa only [Fintype.card_coe] using (product_bound T p n).trans (Nat.mul_le_mul hb ha)

theorem Cycle.gap (C : Cycle R) (hR : ∀ i, R i i) (hc : Normal c) (hn : C.weight c ≤ 0)
    {r s : ℝ} (hr : Rate (cost R c) r) (hs : Envelope (alpha R c) s) :
    C.nodes.card / ((C.nodes.card - 1 : ℕ) : ℝ) ≤ r ∧ s ≤ ((Fintype.card X - 1 : ℕ) : ℝ) := by
  have hh : (0 : ℝ) < ((C.nodes.card - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := C.two;omega)
  refine ⟨root_lower hr.2.2 (by positivity) ?_,root_upper hs.2.2 (by positivity) ?_⟩
  · intro n _
    rw [div_pow,div_le_iff₀ (pow_pos hh _)]
    exact_mod_cast C.filters hR hc hn n
  exact fun n _ => by exact_mod_cast C.packing hR hc hn n

theorem dichotomy (hR : ∀ i, R i i) (hc : Normal c)
    {r s : ℝ} (hr : Rate (cost R c) r) (hs : Envelope (alpha R c) s) :
    (r = 1 ↔ ∀ C : Cycle R, 0 < C.weight c) ∧
    (s = Fintype.card X ↔ ∀ C : Cycle R, 0 < C.weight c) := by
  by_cases hp : ∀ C : Cycle R, 0 < C.weight c
  · obtain ⟨h₁,h₂⟩ := positive_rates hc hp hr hs
    exact ⟨iff_of_true h₁ hp,iff_of_true h₂ hp⟩
  have hn := hp
  push Not at hn
  obtain ⟨C,h⟩ := hn
  obtain ⟨ha,hb⟩ := C.gap hR hc h hr hs
  have h₂ := C.two
  have h₃ := card_le_univ C.nodes
  refine ⟨iff_of_false ?_ hp,iff_of_false ?_ hp⟩
  · intro he
    rw [he,div_le_one (Nat.cast_pos.mpr (by omega))] at ha
    have : C.nodes.card ≤ C.nodes.card - 1 := by exact_mod_cast ha
    omega
  intro he
  rw [he] at hb
  have : Fintype.card X ≤ Fintype.card X - 1 := by exact_mod_cast hb
  omega
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
