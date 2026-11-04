import MettapediaFourColor.FanHoleBatchOutput

/-!
# Why isolated pentagons defeat pentagonal fan supply

Suppose every degree-five vertex has even neighbours, and no two
degree-five vertices share a neighbour. Filling a selected pentagon flips
its root's parity, while no other selected pentagon can change that root.
Thus a nonempty pentagonal selection cannot cancel parity. This is an
obstruction to this operation, not to colouring or compositional proofs.
-/

namespace FourColor.IsolatedPentagonObstruction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleStar FanHoleBatch
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def root (s : Site R) : V := neighbour (n := FanHoleStencil.size s.hexagon) R s.dart 0

theorem root_adj (s : Site R) : (rotationPrimalGraph R).Adj s.hub (root R s) :=
  ⟨s.dart,rfl,rfl⟩

theorem contribution_zero (s : Site R) (v : V)
    (apart : ¬ (rotationPrimalGraph R).Adj s.hub v) : s.contribution v = 0 := by
  have away (i : Fin (FanHoleStencil.size s.hexagon)) : neighbour R s.dart i ≠ v := by
    intro equal
    apply apart
    exact ⟨spoke R s.dart i,spoke_source R s.dart i,equal⟩
  simp [Site.contribution,parityContribution,away]

theorem root_contribution (s : Site R) (pentagon : s.hexagon = false) :
    s.contribution (root R s) = 1 := by
  have one : (1 : Fin (FanHoleStencil.size s.hexagon)) ≠ 0 := by
    rw [pentagon]
    decide
  have first : neighbour R s.dart (1 : Fin (FanHoleStencil.size s.hexagon)) ≠ root R s :=
    fun eq => one (s.boundary eq)
  have last : neighbour R s.dart (-1 : Fin (FanHoleStencil.size s.hexagon)) ≠ root R s :=
    fun eq => (neg_ne_zero.mpr one) (s.boundary eq)
  unfold Site.contribution parityContribution
  rw [if_neg first,if_neg last]
  simp [root,pentagon,FanHoleStencil.size]

/-- A geometric separation condition on all eligible degree-five centres. -/
def Isolated : Prop := ∀ u, degree R u = 5 → ∀ v, (rotationPrimalGraph R).Adj u v →
  Even (degree R v) ∧ ∀ w, w ≠ u → degree R w = 5 → ¬ (rotationPrimalGraph R).Adj w v

theorem no_nonempty_pentagonal_cancellation {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (sites : I → Site R) (independent : Independent R sites)
    (pentagonal : ∀ i, (sites i).hexagon = false) (isolated : Isolated R) :
    ¬ Cancel sites := by
  intro cancel
  let i : I := Classical.choice inferInstance
  let v := root R (sites i)
  have five (j : I) : degree R (sites j).hub = 5 := by
    change degree R (R.vertOf (sites j).dart) = 5
    rw [(sites j).arity,pentagonal]
    rfl
  have data := isolated (sites i).hub (five i) v (root_adj R (sites i))
  have retained : v ∈ Kept sites := by
    intro j same
    by_cases equal : i = j
    · subst j
      exact (root_adj R (sites i)).ne same.symm
    · exact (independent equal).2 (same ▸ root_adj R (sites i))
  have total : (∑ j : I, (sites j).contribution v) = 1 := by
    rw [Finset.sum_eq_single i]
    · exact root_contribution R (sites i) (pentagonal i)
    · intro j _ different
      exact contribution_zero R (sites j) v
        (data.2 (sites j).hub (independent different).1 (five j))
    · simp
  have parity := cancel v retained
  rw [total] at parity
  have even := Nat.even_iff.mp data.1
  omega

end
end FourColor.IsolatedPentagonObstruction
