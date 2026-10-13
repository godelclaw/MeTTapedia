import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import Mathlib.Tactic

/-! # Exact defect accounting for physical Kempe switches

A proper three-colour assignment at an ordered cubic star has one of two
cyclic orientations. A component switch reverses the orientation at exactly
the vertices it touches. Consequently, internal edges change singularity
exactly on the cut of those vertices. The defect-count change is the cut size
minus twice the number of previously non-singular edges on that cut.

This is the local accounting behind the contractible monochromatic circuit
switch used by Fisk; see Ozeki, *Kempe equivalence classes of cubic graphs
embedded on the projective plane*, section 6.1 (2019). No even-face assumption
is needed for the cut identity.
The identity supplies neither a decreasing cut nor a successful L0 choice.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw

open IncidenceKempeSwitch GoertzelV24ForkInterfaceSupport
open scoped BigOperators

def cyclicOrientation (a b c : Fin 3) : Bool :=
  decide ((a = 0 ∧ b = 1 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1))

theorem cyclicOrientation_rotate (a b c : Fin 3) :
    cyclicOrientation b c a = cyclicOrientation a b c := by
  revert a b c
  decide +kernel

/-- Start both ordered stars at their common edge, with colours `a,b,c` and
`a,d,e`. Their orientations agree exactly when the two adjacent facial
colours `c` and `d` differ. Rotation of either star preserves its orientation. -/
theorem cyclicOrientation_shared_edge (a b c d e : Fin 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e) :
    (cyclicOrientation a b c == cyclicOrientation a d e) = !(c == d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> simp_all
  all_goals decide +kernel

theorem cyclicOrientation_swap (r s a b c : Fin 3)
    (pair : r ≠ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cyclicOrientation (Equiv.swap r s a) (Equiv.swap r s b)
      (Equiv.swap r s c) = !(cyclicOrientation a b c) := by
  revert r s a b c
  decide +kernel

def flip (spin selected : V → Bool) (v : V) : Bool :=
  if selected v then !(spin v) else spin v

def nonsingular (ends : U → V × V) (spin : V → Bool) (e : U) : Bool :=
  spin (ends e).1 == spin (ends e).2

def cut (ends : U → V × V) (selected : V → Bool) (e : U) : Bool :=
  !(selected (ends e).1 == selected (ends e).2)

def indicator : Bool → ℤ
  | false => 0
  | true => 1

def count (edges : Finset U) (ends : U → V × V) (spin : V → Bool) : ℤ :=
  ∑ e ∈ edges, indicator (nonsingular ends spin e)

def cutSize (edges : Finset U) (ends : U → V × V) (selected : V → Bool) : ℤ :=
  ∑ e ∈ edges, indicator (cut ends selected e)

def cutDefects (edges : Finset U) (ends : U → V × V)
    (spin selected : V → Bool) : ℤ :=
  ∑ e ∈ edges, indicator (nonsingular ends spin e && cut ends selected e)

private theorem indicator_flip (a b x y : Bool) :
    indicator ((if x then !a else a) == (if y then !b else b)) =
      indicator (a == b) + indicator (!(x == y)) -
        2 * indicator ((a == b) && !(x == y)) := by
  revert a b x y
  decide +kernel

/-- The exact cut formula for any finite set of literal edges. -/
theorem count_flip (edges : Finset U) (ends : U → V × V)
    (spin selected : V → Bool) :
    count edges ends (flip spin selected) = count edges ends spin +
      cutSize edges ends selected - 2 * cutDefects edges ends spin selected := by
  unfold count cutSize cutDefects
  calc
    _ = ∑ e ∈ edges, (indicator (nonsingular ends spin e) +
        indicator (cut ends selected e) -
          2 * indicator (nonsingular ends spin e && cut ends selected e)) := by
      apply Finset.sum_congr rfl
      intro e _
      exact indicator_flip _ _ _ _
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

section Physical
attribute [local instance] Classical.propDecidable
variable {V E U : Type*} [DecidableEq V]
  {inc : E → Finset V} {retained : Finset E}
  (star : V → Fin 3 → E)
  (star_mem : ∀ v i, star v i ∈ retained)
  (star_inc : ∀ v i, v ∈ inc (star v i))
  (star_injective : ∀ v, Function.Injective (star v))
  (C : (IncidenceKempeSwitch.graph inc retained).Coloring (Fin 3))

def orientation (v : V) : Bool :=
  cyclicOrientation (C (star v 0)) (C (star v 1)) (C (star v 2))

include star_mem star_inc star_injective

theorem star_distinct (v : V) {i j : Fin 3} (different : i ≠ j) :
    C (star v i) ≠ C (star v j) := by
  apply C.valid
  exact ⟨fun h => different (star_injective v h), star_mem v i, star_mem v j,
    v, Finset.mem_inter.mpr ⟨star_inc v i, star_inc v j⟩⟩

variable (r s : Fin 3) (K : (C.bicoloredSubgraph r s).ConnectedComponent)

/-- This orientation flip is derived from the actual component operation. -/
theorem orientation_switch (pair : r ≠ s) :
    orientation star (C.swapOnKempeComponent r s K) =
      flip (orientation star C) (fun v => decide (Touches C r s K v)) := by
  classical
  funext v
  unfold orientation flip
  have atStar (i : Fin 3) := switch_at_vertex C r s K (star_mem v i) (star_inc v i)
  rw [atStar 0, atStar 1, atStar 2]
  by_cases touched : Touches C r s K v
  · simp only [touched, decide_true, ↓reduceIte]
    exact cyclicOrientation_swap _ _ _ _ _ pair
      (star_distinct star star_mem star_inc star_injective C v (by decide))
      (star_distinct star star_mem star_inc star_injective C v (by decide))
      (star_distinct star star_mem star_inc star_injective C v (by decide))
  · simp [touched]

/-- No candidate boundary matching is assumed: the cut is the contact set of
one specified current physical component. Closed components are included. -/
theorem switch_count (edges : Finset U) (ends : U → V × V) (pair : r ≠ s) :
    count edges ends (orientation star (C.swapOnKempeComponent r s K)) =
      count edges ends (orientation star C) +
        cutSize edges ends (fun v => decide (Touches C r s K v)) -
          2 * cutDefects edges ends (orientation star C)
            (fun v => decide (Touches C r s K v)) := by
  classical
  rw [orientation_switch star star_mem star_inc star_injective C r s K pair]
  exact count_flip _ _ _ _

end Physical
end Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw
