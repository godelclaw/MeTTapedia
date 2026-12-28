import MettapediaFourColor.LocalPortFloodErase
import MettapediaFourColor.LocalPortBatchPair

/-!
# Two forced odd walks at every exposed low neighbour
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

open FourColor.Augment.Local.Port.Height.Flood

/-- All starts are available to the obstruction test. In particular at
least one start exists, and the same two tests hold after changing it. -/
def OddSupply (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃a x⦄, 7 ≤ G.degree a → G.Adj a x → G.degree x ≤ 6 →
    (∃ p, Vertex.Proper (Hole G x) p) ∧
    ∀ p, Vertex.Proper (Hole G x) p → ∀ d, d ≠ 0 →
      ∀ b, Path (Hole G x) (cut d p) b → ∀ s, OddPair G x b s

theorem odd_supply [Finite W] [G.LocallyFinite] (erase : EraseLow G)
    (fail : ¬∃ r, Vertex.Proper G r) : OddSupply G := by
  intro a x high adj low
  obtain ⟨p,hp⟩ := erase high adj low
  refine ⟨⟨p,fun _ _ h => hp h.1 h.2.1 h.2.2⟩,?_⟩
  intro q hq d u
  apply (single_site_iff hq u).mp
  rintro ⟨r,_,full⟩
  exact fail ⟨r,full⟩

/-- Any proposed bipartition of each side gives a real start. -/
theorem OddSupply.every [G.LocallyFinite] (h : OddSupply G) {a x : W}
    (high : 7 ≤ G.degree a) (adj : G.Adj a x) (low : G.degree x ≤ 6)
    (ok : Viable (Hole G x) b) : ∀ s, OddPair G x b s := by
  obtain ⟨c,r⟩ := viable_iff.mp ok
  have t : Together (Hole G x) b c := fun _ _ e eq => r ⟨e,eq⟩
  let d : Ink := (1,0)
  let e : Ink := (0,1)
  have u : d ≠ 0 := by decide +kernel
  obtain ⟨p,hp,k,_⟩ := t.paint u (show e ≠ 0 by decide +kernel) (by decide +kernel)
  exact (h high adj low).2 p hp d u b (k ▸ .refl)

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
