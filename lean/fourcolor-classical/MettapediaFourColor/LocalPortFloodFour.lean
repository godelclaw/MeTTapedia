import MettapediaFourColor.LocalPortFloodTied

/-!
# Two lost radial neighbours and two lost rim neighbours
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {S : Set W} {U Y : Finset W} {a : W}

/-- The order on the four losses is immaterial. The first pair lies
inside the hole and the last pair on its boundary. -/
theorem four_losses {K : Set W} {b c : W} (dual : Twice H) (single : Single H S U)
    (small : H.degree a ≤ 5) (pin : Double H K a) (dead : ∀ i ∈ K, i ∉ U)
    (bc : b ≠ c) (l : H.Adj a b) (r : H.Adj a c) (left : b ∉ K) (right : c ∉ K)
    (x : b ∉ U) (y : c ∉ U) : ¬OpenAt H S U a := by
  obtain ⟨i,u,j,v,n,e,f⟩ := pin
  have bi : b ≠ i := fun t => left (t.symm ▸ u)
  have bj : b ≠ j := fun t => left (t.symm ▸ v)
  have ci : c ≠ i := fun t => right (t.symm ▸ u)
  have cj : c ≠ j := fun t => right (t.symm ▸ v)
  apply unexposed dual single small ![i,j,b,c]
  · intro p q eq
    fin_cases p <;> fin_cases q <;> simp_all
  · intro p
    fin_cases p
    · exact e.symm
    · exact f.symm
    · exact l
    exact r
  intro p
  fin_cases p
  · exact dead i u
  · exact dead j v
  · exact x
  exact y

end Flood

end
end FourColor.Augment.Local.Port.Height
