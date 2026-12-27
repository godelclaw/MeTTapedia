import MettapediaFourColor.LocalPortFloodBlock

/-!
# A multiple loss in the remaining core occurs only at degree seven or above
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [Fintype W] [H.LocallyFinite]

def Stalled (H : SimpleGraph W) (S : Set W) (U : Finset W) :=
  ∀ i ∈ U, i ∉ S → ¬Exits H S U i

omit [H.LocallyFinite] in
theorem Block.actual (t : Block H S (shore H U) a) : a ∈ U := by
  obtain ⟨_,_,_,e,_,x,_⟩ := t.2.2
  exact under_shore e t.1 x

theorem Block.large (t : Block H S (shore H U) a) (hard : Stalled H S U) :
    7 ≤ H.degree a := by
  obtain ⟨i,j,n,f,g,x,y⟩ := t.2.2
  by_contra! h
  exact hard a t.actual t.2.1 (two (by omega) (off_shore.mp x).1 f n.symm g
    (.inl (off_shore.mp y).1))

omit [H.LocallyFinite] in
theorem Block.neighbour (t : Block H S (shore H U) a) (hard : Stalled H S U) :
    ∃ v, H.Adj a v ∧ v ∈ shore H U := by
  by_contra! n
  exact hard a t.actual t.2.1 ⟨∅,by simp,by simp,
    fun i m e => False.elim (n i e (on_shore m))⟩

omit [H.LocallyFinite] in
theorem shore_loss : Single H S (shore H U) ↔ ¬∃ i, Block H S (shore H U) i := by
  constructor
  · rintro h ⟨i,m,e,j,k,n,f,g,q,r⟩
    exact n (h i m e j k f g q r)
  intro h i m e j k f g q r
  by_contra n
  exact h ⟨i,m,e,j,k,n,f,g,q,r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
