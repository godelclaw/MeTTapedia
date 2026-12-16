import Mettapedia.Combinatorics.WitnessRigidity.NonnegativeBoxes

/-!
# Probe algebra for a union of independent events

The indicator of no success is a pure translate times a scale.
This law multiplies even when the sizes of the underlying
coordinate sets differ.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}

structure Probe.Bundle (p : Probe D) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m s : ℕ) (P : D.Out → Prop) : Prop where
  tree : Formula D
  valid : p.Valid K m
  free : p.Translates K m (fun _ => True) s
  miss : ∀ u : ℤ → K, Recurs m u → ∀ i,
    p.score (fun w => ¬P w) u i = (m:K)^s * u (i-↑s)

structure Probe.Group (p : Probe D) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) (P : D.Out → Prop) : Prop where
  base : p.Bundle K m 1 P
  hit : p.Single K m P 0
  failure : p.Single K m (fun w => ¬P w) (-1)

theorem Probe.Group.free (h : p.Group K m P) : p.Single K m (fun _ => True) 1 := by
  simpa only [Nat.cast_one] using h.base.free.single ⟨_,.free h.base.tree⟩

theorem Probe.Bundle.append (h : p.Bundle K m s P) (g : q.Bundle K m n R) (a : Bool) :
    (p.prod q a).Bundle K m (s+n) (fun w => P w.1 ∨ R w.2) where
  tree := .node a h.tree g.tree
  valid := h.valid.prod g.valid h.tree g.tree a
  free := by
    simpa only [and_true,Nat.cast_add] using h.free.prod g.free a
  miss := by
    intro u e i
    simp only [not_or]
    rw [score_prod p q a (fun x => ¬P x) (fun y => ¬R y),h.miss _ (score_step _ _ e),g.miss u e,pow_add,Nat.cast_add]
    rw [show i - (s:ℤ) - (n:ℤ) = i - (↑s+↑n) by omega,mul_assoc]

theorem Probe.Bundle.score_eq (h : p.Bundle K m s P) (e : Recurs m u) (i : ℤ) :
    p.score P u i = u (i+↑s) - (m:K)^s*u (i-↑s) := by
  have r := p.score_add P u i
  rw [h.free u e,h.miss u e] at r
  exact eq_sub_of_add_eq r

theorem Probe.Bundle.odd (h : p.Bundle K m (2*s+1) P) (r : 2 ≤ m)
    (e : p.Single K m P 0) : D.Optimum K P (oddCost m s) := by
  apply h.valid.optimum (j := 0) (dual_bounded r) e
  · rintro _ rfl
    exact dual_zero m
  rw [h.score_eq (dual_bounded r).step,dual_odd r]

theorem Probe.Bundle.even (h : p.Bundle K m (2*s+2) P) (r : 2 ≤ m)
    (e : p.Tiling K m P (fun z => z = 1 ∨ z = -1)) : D.Optimum K P (evenCost m s) := by
  apply h.valid.optimum (j := 1) (dual_bounded r) e
  · rintro _ (rfl|rfl)
    · exact dual_two m
    exact dual_zero m
  rw [h.score_eq (dual_bounded r).step,dual_even r]

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
