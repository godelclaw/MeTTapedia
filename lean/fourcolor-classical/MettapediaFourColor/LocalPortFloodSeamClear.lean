import MettapediaFourColor.LocalPortFloodLocalSeam

/-!
# An order along the perimeter alone rules out surviving seams
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i : Fin k} {r s v : W} {U : Finset W} {S : Set W}
variable [H.LocallyFinite] [Fintype W]

theorem Band.seam_clear (g : Band H K z) (row : Around H) (dual : Twice H)
    (low : ∀ i, T i → H.degree (z i) ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (single : Single H (Support K z T) U)
    (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H (Support K z T) U) (entry : Entry H (Support K z T) U)
    (quiet : ∀ i ∈ K, ¬OpenAt H (Support K z T) U i)
    {R : Fin k → Prop} (active : ∀ i, T i → 6 ≤ H.degree (z i) → R i)
    {h : Fin k → ℕ} (rank : Order R h) : ¬∃ x, AtRisk H (Support K z T) U x :=
  g.seam_local (B := Support K z T) row dual low ind pins sides sub
    ⟨Set.Subset.rfl,single,fun _ _ _ l => l.2⟩ gone apart entry quiet active rank

end Flood

end
end FourColor.Augment.Local.Port.Height
