import MettapediaFourColor.AugmentBatch
import MettapediaFourColor.AugmentCrossing
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # Phase compatibility of simultaneous crossings -/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V I : Type} {G M N : SimpleGraph V} {q : V → F2}

def residual (G N : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬N.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem failed_iff [Fintype V] (s : State G M q) (m : PairingChange G N) :
    ¬Compatible G M N q ↔ ∃ x, ∃ w : (residual G N).Walk x x, Odd w.length := by
  let e : F2 ≃ Fin 2 := Fintype.equivOfCardEq (by decide +kernel)
  have f : (∃ r, State G N r) ↔ (residual G N).Colorable 2 := by
    constructor
    · rintro ⟨r,h⟩
      exact ⟨Coloring.mk (fun v => e (r v)) fun {x y} k eq =>
        h.signs k.1 k.2 (e.injective eq)⟩
    rintro ⟨c⟩
    exact ⟨fun v => e.symm (c v),m.sub,m.unique,fun {x y} g h eq =>
      c.valid (show (residual G N).Adj x y from ⟨g,h⟩) (e.symm.injective eq)⟩
  have even : (residual G N).Colorable 2 ↔
      ∀ x, ∀ w : (residual G N).Walk x x, Even w.length :=
    two_colorable_iff_forall_loop_even (G := residual G N)
  rw [exact_repair s m,f,even]
  simp only [not_forall,Nat.not_even_iff_odd]

namespace Crossing
variable (c : Crossing G M q I) [Nonempty I] [Fintype V] [Fintype I]

include c in
theorem advance (s : State G M q) :
    ∃ N r, State G N r ∧ Compatible G M N q ∧
      rank N < rank M ∧ rank N + Fintype.card I = rank M := by
  have h := (c.batch s).joint s (c.lift s)
  exact ⟨_,_,c.lift s,h.1,h.2,c.gain s⟩

end Crossing
end
end FourColor.Augment
