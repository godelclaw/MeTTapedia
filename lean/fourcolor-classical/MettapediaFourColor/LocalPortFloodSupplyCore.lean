import MettapediaFourColor.LocalPortFloodRetained
import MettapediaFourColor.LocalPortFloodLocalSeam

/-!
# Two ways to start the same boundary argument
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} {S : Set W} {U Y : Finset W} {z : Fin k → W}

/-- The second branch uses an actual field on the exterior. No
equality on the chosen anchors is assumed. -/
def Supply (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y : Finset W)
    (z : Fin k → W) :=
  Access H S Y ∨ (FieldOn H Y ∧ ∀ i w, H.Adj (z i) w → H.degree w ≤ 6)

variable [H.LocallyFinite]

theorem Stalled.near (h : Stalled H S U)
    (low : ∀ i w, H.Adj (z i) w → H.degree w ≤ 6) :
    Trusted H S (watch H S U) U z := by
  refine ⟨fun _ l => .inl l,watch_loss,?_⟩
  rintro i w e ⟨m,l|⟨_,off,x,y,n,f,g,a,b⟩⟩
  · exact l
  exact (h w m off (two (low i w e) a f n.symm g (.inl b))).elim

theorem supply_core [Finite W] (surf : Surface H) (link : Linked H S) (apart : Apart H S Y)
    (pair : ∀ i, i ∉ Y → ∃ j, j ∉ Y ∧ H.Adj i j)
    (hole : ∃ w, w ∉ Y) (start : Exposed H S Y) (supply : Supply H S Y z)
    (secure : ∀ V ⊆ Y, (∀ i, i ∉ Y → ¬OpenAt H S V i) → Tight H S Y V)
    (no : ¬∃ p, Holds H S Y p) :
    ∃ U ⊆ Y, ∃ B, Trusted H S B U z ∧ (∀ i, i ∉ Y → ¬OpenAt H S U i) ∧
      ∃ x, AtRisk H S U x := by
  rcases supply with clear|⟨field,low⟩
  · obtain ⟨U,sub,live,single,q⟩ :=
      access_core surf link apart pair start clear secure no
    refine ⟨U,sub,S,⟨Set.Subset.rfl,single,fun _ _ _ l => l.2⟩,q,?_⟩
    have safe : Apart H S U := fun _ _ i j => apart ⟨sub i.1,i.2⟩ ⟨sub j.1,j.2⟩
    obtain ⟨w,m⟩ := hole
    obtain ⟨b,n,e⟩ := pair w m
    exact first_risk surf.connected surf.around surf.twice safe single (x := w)
      ⟨mt (@sub w) m,b,mt (@sub b) n,e⟩ live
  obtain ⟨U,sub,hard,f⟩ := retained surf.planar link no
  refine ⟨U,sub,_,hard.near low,start U sub hard,?_⟩
  have safe : Apart H S U := fun _ _ i j => apart ⟨sub i.1,i.2⟩ ⟨sub j.1,j.2⟩
  exact Classical.byContradiction fun none => f (field.isolate sub safe none)

end Flood

end
end FourColor.Augment.Local.Port.Height
