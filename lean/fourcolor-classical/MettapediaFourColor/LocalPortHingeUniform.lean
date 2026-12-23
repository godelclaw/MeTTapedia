import MettapediaFourColor.LocalPortHingeSwap

/-!
# Conditional uniformity at one opening

Observe the whole closed neighbourhood of w. For each value of
that observation, and within the same exterior class, the colour
of u is uniform over the three colours other than that of v.
The statement below uses integer sums so no denominator or
nonemptiness condition is needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {h v u w y : W} {R : Data G}
  {p q : W → Ink} {a : Ink} {P : (W → Ink) → Prop}
local notation "H" => erase G (· = h)

def sumAt [Fintype W] [DecidableEq W] (P : (W → Ink) → Prop) (G : SimpleGraph W)
    (h v : W) (f : (W → Ink) → ℤ) :=
  ∑ p : W → Ink, if mark P G h v p then f p else 0

def choices (v : W) (f : (W → Ink) → Ink → ℤ) (p : W → Ink) :=
  ∑ t : Ink, if t ≠ p v then f p t else 0

variable (b : Sides R h v u w) (st : Stable (erase G (· = h)) P)
  (no : ∀ q, P q → ¬Vertex.Proper G q) {f : (W → Ink) → Ink → ℤ}

private theorem three (v : Ink) (m : ℤ) : (∑ t : Ink, if t ≠ v then m else 0) = 3*m := by
  rw [← Triangle.four_eq]
  have cases : v = 0 ∨ v = (0,1) ∨ v = (1,0) ∨ v = (1,1) :=
    (show ∀ x : Ink, x = 0 ∨ x = (0,1) ∨ x = (1,0) ∨ x = (1,1) by decide +kernel) _
  have nz₁ : (0 : Ink) ≠ (0,1) := by decide
  have nz₂ : (0 : Ink) ≠ (1,0) := by decide
  have nz₃ : (0 : Ink) ≠ (1,1) := by decide
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num [Triangle.four,nz₁,nz₂,nz₃] <;> ring

variable [Fintype W] [DecidableEq W]
include b st no

theorem over_middle (locality : Dependent G w f) :
    sumAt P G h v (fun p => f p (p u)) =
    ∑ p : W → Ink, if mark P G h v p ∧ p u = p w then choices v f p else 0 := by
  let L (s : (W → Ink) × Ink) :=
    if mark P G h v s.1 ∧ s.2 = s.1 w then f s.1 (s.1 u) else 0
  let T (s : (W → Ink) × Ink) :=
    if mark P G h v s.1 ∧ s.1 u = s.1 w ∧ s.2 ≠ s.1 v then f s.1 s.2 else 0
  let sw := Pairing G h u
  let r : (W → Ink) × Ink ≃ (W → Ink) × Ink :=
    ⟨sw,sw,swap_twice _ _ _,swap_twice _ _ _⟩
  have reindex : ∑ s, L s = ∑ s, T s :=
    (Finset.sum_congr rfl fun s _ => show L s = T (r s) from
      pair_weight b st no locality s.1 s.2).trans (Equiv.sum_comp r T)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at reindex
  refine Eq.trans ?_ (reindex.trans ?_)
  · unfold sumAt
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : mark P G h v p
    · simp [L,eq_true hp]
    simp [L,hp]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : mark P G h v p ∧ p u = p w
  · simp only [T,choices,eq_true hp.1,hp.2,true_and,eq_self,ite_true]
  rw [ite_eq_right hp]
  exact Finset.sum_eq_zero fun a _ => ite_eq_right fun e => hp ⟨e.1,e.2.1⟩

theorem uniform (locality : Dependent G w f) :
    3 * sumAt P G h v (fun p => f p (p u)) = sumAt P G h v (choices v f) := by
  have held : Dependent G w (fun p _ => choices v f p) := by
    intro p q eq _
    simp only [choices,eq v (.inr b.after.symm),locality eq]
  have e := over_middle b st no held
  change sumAt P G h v (choices v f) = _ at e
  rw [over_middle b st no locality,e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · exact (three (p v) _).symm
  exact mul_zero _


end
end FourColor.Augment.Local.Port.Dual.Moment.Hinge
