import Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Complete colouring information in a defect observation

On a connected retained vertex graph, the full non-singular-edge observation
and one ordered cubic root star determine a proper three-edge colouring.
The proof propagates along actual shared edges: equal defect observations
propagate orientation equality, and orientation plus one edge colour fixes
the other two colours at a cubic star.

The internal edge identities and all cyclic stars are retained. This is not
a bounded interface or a successful Kempe-selection theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectObservation

open KempeDefectCutLaw

def spin (word : Fin 3 → Fin 3) : Bool :=
  cyclicOrientation (word 0) (word 1) (word 2)

/-- All proper ordered cubic stars are covered by the same six permutations. -/
theorem star_eq_of_spin_and_slot (a b : Fin 3 → Fin 3)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (sameSpin : spin a = spin b) (i : Fin 3) (sameColour : a i = b i) : a = b := by
  revert a b i
  decide +kernel

private theorem orientation_cancel (a b c : Bool) (h : (a == b) = (a == c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

section Connected
variable {V E : Type*} (G : SimpleGraph V) (star : V → Fin 3 → E)
  (shared : ∀ {u v}, G.Adj u v → ∃ i j, star u i = star v j)
  (f g : E → Fin 3)
  (properF : ∀ v, Function.Injective (f ∘ star v))
  (properG : ∀ v, Function.Injective (g ∘ star v))
  (sameDefects : ∀ {u v}, G.Adj u v →
    (spin (f ∘ star u) == spin (f ∘ star v)) =
      (spin (g ∘ star u) == spin (g ∘ star v)))

include shared properF properG sameDefects

theorem propagate {u v : V} (adjacent : G.Adj u v)
    (sameAt : f ∘ star u = g ∘ star u) : f ∘ star v = g ∘ star v := by
  have atU : spin (f ∘ star u) = spin (g ∘ star u) := congrArg spin sameAt
  have along := sameDefects adjacent
  rw [← atU] at along
  have atV := orientation_cancel _ _ _ along
  obtain ⟨i, j, edgeSame⟩ := shared adjacent
  apply star_eq_of_spin_and_slot _ _ (properF v) (properG v) atV j
  change f (star v j) = g (star v j)
  rw [← edgeSame]
  exact congrFun sameAt i

theorem stars_eq_of_connected (connected : G.Connected) (root : V)
    (sameRoot : f ∘ star root = g ∘ star root) : ∀ v, f ∘ star v = g ∘ star v := by
  have along : ∀ {u v}, G.Walk u v →
      f ∘ star u = g ∘ star u → f ∘ star v = g ∘ star v := by
    intro u v walk
    induction walk with
    | nil => exact fun h => h
    | cons adjacent _ ih =>
        exact fun h => ih (propagate G star shared f g properF properG sameDefects adjacent h)
  intro v
  exact (connected root v).elim fun walk => along walk sameRoot

theorem field_eq_of_connected (connected : G.Connected) (root : V)
    (sameRoot : f ∘ star root = g ∘ star root)
    (covered : ∀ e, ∃ v i, star v i = e) : f = g := by
  have atStar := stars_eq_of_connected G star shared f g properF properG sameDefects
    connected root sameRoot
  funext e
  obtain ⟨v, i, he⟩ := covered e
  rw [← he]
  exact congrFun (atStar v) i

end Connected
end Mettapedia.GraphTheory.FourColor.KempeDefectObservation
