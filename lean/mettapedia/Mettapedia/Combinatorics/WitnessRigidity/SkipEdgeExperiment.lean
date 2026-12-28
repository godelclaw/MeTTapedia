import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeSelection

/-!
# Pricing the controlled edge experiment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}

structure Experiment (G : I → I → Prop) (H K : Finset (I × I)) (d : B → Block I)
    (a c : B) (h r : ℕ) (z : Bits I) (m w : Bits I → ℝ) : Prop where
  group : Induced G K
  pins : Pins G (excluded K) z m
  cell : Cell G d a c (excluded K) z w
  prior : ∀ x, w x ≤ m x
  selected : ∀ x, w x ≠ 0 → Direct G H d a c h r x
  same : ∀ x, w x ≠ 0 → K = released G H (outside d a c) x
  law : ∀ p : K, Isolated m (lhs K p) (rhs K p) (1/300)

variable (T : Experiment G H K d a c h r z m w)

include T in
theorem Experiment.sep :
    Separate (view I) (view I) (used d a c (excluded K) z w) :=
  T.cell.separate fun x hx _ ha hc => overlap_control (T.selected _ hx).clean (T.same x hx) ha hc

include T in
theorem Experiment.cost (hx : w x ≠ 0) :
    (activeEdges (lhs K) (rhs K) x
      ((view I).reads (recordOf (d a) (excluded K) z x))
      ((view I).reads (recordOf (d c) (excluded K) z x))).card ≤ r := by
  rw [reads_id _ (T.cell.frozen _ hx),reads_id _ (T.cell.frozen _ hx)]
  exact (active_control (T.selected _ hx).clean _ (T.same x hx)).trans_eq (T.selected _ hx).active

include T in
theorem Experiment.fixed (hx : w x ≠ 0) :
    FrozenOff m x
      ((view I).reads (recordOf (d a) (excluded K) z x) ∪
       (view I).reads (recordOf (d c) (excluded K) z x)) univ (lhs K) (rhs K) := by
  rw [reads_id _ (T.cell.frozen _ hx),reads_id _ (T.cell.frozen _ hx)]
  exact no_exterior _ _ _ _ _

include T in
theorem Experiment.savings [Nonempty I] (hn : a ≠ c) :
    (∑ x, w x)^3 * (1 + 1/300)^h ≤ (1 + 1/300 : ℝ)^(2 * r) := by
  have hh : ∀ x, w x ≠ 0 → ∃ u v : Fin h → I, Selected G K d a c z x u v :=
    fun x hx => selection T.group T.pins.sym hn (T.cell.frozen _ hx) (T.same _ hx)
      (T.selected _ hx).all
  choose! u v hv using hh
  rw [← Fintype.card_fin h]
  exact T.cell.slice.savings T.pins.toDistribution T.prior
    (deterministic _ T.cell.frozen) (deterministic _ T.cell.frozen) T.sep
    (by norm_num) T.group.pairs T.law (fun _ hx => T.fixed hx) (by norm_num)
    r (fun _ hx => T.cost hx) (a₁ := u) (b₁ := v) hv

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
