import MettapediaFourColor.LocalPortFloodFort

/-!
# The stronger boundary test with pairs of isolated deletions removed
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

variable [H.LocallyFinite]

def Access (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y : Finset W) :=
  Clear H S Y ∨ (Sides H ∧ Square H ∧ Broad H Y ∧ ¬∃ X, Fort H S Y X)

theorem access_core [Finite W] (surf : Surface H) (link : Linked H S) (apart : Apart H S Y)
    (pair : ∀ i, i ∉ Y → ∃ j, j ∉ Y ∧ H.Adj i j)
    (start : Exposed H S Y) (access : Access H S Y)
    (secure : ∀ V ⊆ Y, (∀ i, i ∉ Y → ¬OpenAt H S V i) → Tight H S Y V)
    (no : ¬∃ p, Holds H S Y p) :
    ∃ U ⊆ Y, (∃ i ∈ U, i ∉ S) ∧ Single H S U ∧ ∀ i, i ∉ Y → ¬OpenAt H S U i := by
  rcases access with clear|⟨side,sq,seed,blocked⟩
  · exact clear_core surf link apart pair start clear secure no
  let _ := Fintype.ofFinite W
  obtain ⟨U,sub,_,⟨a,m,t⟩,hard⟩ := core surf.planar link
    (fun _ x _ y i j => apart ⟨x,i⟩ ⟨y,j⟩) no
  have quiet := start U sub hard
  have inside := bank_subset sub seed
  have silent (i) (n : i ∉ Y) : ¬OpenAt H S (bank H U) i := by
    rintro ⟨j,e,m',s⟩
    exact quiet i n ⟨j,e,under_bank e.symm m' (mt (@inside i) n),s⟩
  exact ⟨bank H U,inside,⟨a,on_bank m,t⟩,
    (loss_or_fort surf.around side sq inside hard silent
      (secure _ inside silent)).resolve_right blocked,silent⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
