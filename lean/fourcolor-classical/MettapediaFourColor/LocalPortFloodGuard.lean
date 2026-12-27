import MettapediaFourColor.LocalPortFloodBarricade

/-!
# Recover the single-loss boundary from the absence of a high obstruction
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [H.LocallyFinite]

theorem clear_low (low : ∀ i ∈ Y, i ∉ S → H.degree i ≤ 6) : Clear H S Y := by
  rintro ⟨X,⟨a,m⟩,all⟩
  obtain ⟨u,n,d,_⟩ := all a m
  exact Nat.not_lt_of_ge (low _ u n) d

theorem clear_core [Finite W] (surf : Surface H) (link : Linked H S) (apart : Apart H S Y)
    (pair : ∀ i, i ∉ Y → ∃ j, j ∉ Y ∧ H.Adj i j)
    (start : Exposed H S Y) (clear : Clear H S Y)
    (secure : ∀ V ⊆ Y, (∀ i, i ∉ Y → ¬OpenAt H S V i) → Tight H S Y V)
    (no : ¬∃ p, Holds H S Y p) :
    ∃ U ⊆ Y, (∃ i ∈ U, i ∉ S) ∧ Single H S U ∧ ∀ i, i ∉ Y → ¬OpenAt H S U i := by
  let _ := Fintype.ofFinite W
  obtain ⟨U,sub,_,⟨a,m,t⟩,hard⟩ := core surf.planar link
    (fun _ x _ y i j => apart ⟨x,i⟩ ⟨y,j⟩) no
  have quiet := start U sub hard
  have inside := shore_subset (H := H) sub pair
  have silent (i) (n : i ∉ Y) := quiet_shore (mt (@inside i) n) (quiet i n)
  exact ⟨shore H U,inside,⟨a,on_shore m,t⟩,
    (loss_or_barricade surf.around inside hard quiet (secure _ inside silent)).resolve_right clear,
    silent⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
