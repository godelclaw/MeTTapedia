import MettapediaFourColor.ClosedPairedFanRepair

/-!
# A permitted vertex recolouring is one actual component exchange

If no neighbour has the proposed colour, the old/proposed bicoloured
component at the vertex is a singleton. The resulting complete colouring
has an explicit physical history and retains every other vertex value.
-/
namespace FourColor.SingletonKempeRecolour

open SimpleGraph Color
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V} (C : G.Coloring Color)
  (v : V) (colour : Color)
  (allowed : ∀ w, G.Adj v w → C w ≠ colour)

include allowed in
theorem recolour : ∃ D : G.Coloring Color, ∃ h : History C D,
    h.length ≤ 1 ∧ ∀ w, D w = if w = v then colour else C w := by
  classical
  by_cases same : C v = colour
  · refine ⟨C,.refl C,by change (0 : ℕ) ≤ 1; decide,?_⟩
    intro w
    split_ifs with equal
    · simpa only [equal] using same
    · rfl
  let K := (C.bicoloredSubgraph (C v) colour).connectedComponentMk ⟨v,Or.inl rfl⟩
  have root : v ∈ C.kempeComponentSet (C v) colour K := C.mem_kempeComponentSet_self _
  have closed : ∀ x ∈ [v], ∀ y, G.Adj x y →
      (C y = C v ∨ C y = colour) → y ∈ [v] := by
    intro x member y edge active
    obtain rfl := List.mem_singleton.mp member
    exact (active.elim (fun equal => C.valid edge equal.symm) (allowed y edge)).elim
  let D := C.swapOnKempeComponent (C v) colour K
  refine ⟨D,.cons (.switch C _ _ K) (.refl D),by change (1 : ℕ) ≤ 1; decide,?_⟩
  intro w
  rw [show D w = if w ∈ [v] then Equiv.swap (C v) colour (C w) else C w from
    C.swap_apply_of_chain _ _ K [v] (by simp)
      (by intro x member; obtain rfl := List.mem_singleton.mp member; exact Or.inl rfl)
      closed (by simp) root w]
  simp only [List.mem_singleton]
  split_ifs with equal
  · rw [equal,Equiv.swap_apply_left]
  · rfl

end
end FourColor.SingletonKempeRecolour
