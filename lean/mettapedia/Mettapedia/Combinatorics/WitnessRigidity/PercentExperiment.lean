import Mettapedia.Combinatorics.WitnessRigidity.PercentAfter

/-!
# A direct edge experiment with some occupied edges revealed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {m : Bits I → ℝ}
variable {d : B → Block I} {a c : B} [Fintype I] [Fintype B] {h r e f : ℕ}

/-- Statistics before any occupancy is revealed. -/
structure Profile (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I)
    (a c : B) (h r e f : ℕ) (x : Bits I) : Prop where
  pass : Pass d x
  tests_eq : (tests G H d a c x).card = h
  overlap : onArc H (resting G d a c x) ≤ r
  active : (lit G H d a c x).card ≤ e
  charge : (spent G H d a c x).card ≤ f

def good (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I)
    (a c : B) (T : Finset (I × I)) (x : Bits I) :=
  adequate (spent G H d a c x) (lit G H d a c x) T

def rare : ℝ := 1/17901

variable {w : Bits I → ℝ}

structure Trial (G : I → I → Prop) (H K T : Finset (I × I)) (d : B → Block I)
    (a c : B) (h r e f : ℕ) (z : Bits I) (m w : Bits I → ℝ)
    (D : I → I → Prop := G) : Prop where
  group : Induced G (K \ T)
  law : Law G (excluded (K \ T)) z 17900 m
  outer : ∀ p ∈ K \ T, SkipEdge.Clean G z p
  cell : Cell D d a c (excluded (K \ T)) z w
  prior : ∀ x, w x ≤ m x
  stats : ∀ x, w x ≠ 0 → Profile G H d a c h r e f x
  selected : ∀ x, w x ≠ 0 → good G H d a c T x
  tag : ∀ x, w x ≠ 0 → T ⊆ occupied K x
  same : ∀ x, w x ≠ 0 → K = released G H (outside d a c) x

variable {D : I → I → Prop} (tr : Trial G H K T d a c h r e f z m w D)

include tr in
theorem Trial.bound (hx : w x ≠ 0) :
    Bounds (lhs (K \ T)) (rhs (K \ T))
      ((view I).reads (recordOf (d a) (excluded (K \ T)) z x))
      ((view I).reads (recordOf (d c) (excluded (K \ T)) z x)) x r (e/50) := by
  rw [reads_id _ (tr.cell.frozen _ hx),reads_id _ (tr.cell.frozen _ hx)]
  have he := tr.selected x hx
  refine after_bounds tr.group (T := T) (by rw [tr.same _ hx]) he.1 (tr.stats x hx).overlap ?_
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 50),Nat.mul_comm]
  convert he.2.trans (tr.stats x hx).active using 1
  · rfl
  · apply congrArg (50 * ·)
    apply congrArg Finset.card
    ext p
    simp

include tr in
theorem Trial.saving_on (hn : a ≠ c) {P : Bits I → Prop} (hc : Corners G d P)
    (hw : ∀ x, w x ≠ 0 → P x) :
    (∑ x, w x)^3 * (1+rare)^h * (1-rare)^(4*r) ≤ (1+rare)^(2*(e/50)) := by
  have he (p : ↥(K \ T)) : Isolated m (lhs _ p) (rhs _ p) rare := by
    have hu := bonds tr.group (by norm_num : (0:ℝ) < 17900) tr.law tr.outer p
    norm_num [rare] at hu ⊢
    exact hu
  conv_lhs => lhs;rhs;arg 2;rw [← Fintype.card_fin h]
  refine savings_on tr.cell.slice (fun _ hx => hc.sound tr.cell hn hw hx)
    (fun _ _ hh => hh) tr.law.toDistribution tr.prior
    (deterministic _ tr.cell.frozen) (deterministic _ tr.cell.frozen)
    (by norm_num [rare]) (by norm_num [rare]) tr.group.pairs he ?_ (fun _ hx => tr.bound hx) ?_
  · intro x hx
    rw [reads_id _ (tr.cell.frozen _ hx),reads_id _ (tr.cell.frozen _ hx)]
    exact no_exterior _ _ _ _ _
  · intro x hx
    apply choose_private tr.group tr.law.sym hn (tr.cell.frozen _ hx) _ (tr.stats x hx).tests_eq
    intro p hp
    refine mem_sdiff.mpr ⟨?_,unoccupied hp (tr.tag x hx)⟩
    rw [tr.same x hx]
    exact cuts_released (mem_filter.mp hp).1

theorem Trial.saving (tr : Trial G H K T d a c h r e f z m w) (hn : a ≠ c) :
    (∑ x, w x)^3 * (1+rare)^h * (1-rare)^(4*r) ≤ (1+rare)^(2*(e/50)) :=
  tr.saving_on hn (corners tr.cell.valid (fun _ => True)) (by simp)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
