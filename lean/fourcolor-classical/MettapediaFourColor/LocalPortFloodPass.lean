import MettapediaFourColor.LocalPortFloodRimLoss

/-!
# Exposed seams can pass the obstruction only to other exposed seams along the rim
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

def Flanks (T : Fin k → Prop) :=
  ∀ a, T a → ∃ i j, i ≠ j ∧ Near a i ∧ Near a j ∧ ¬T i ∧ ¬T j

theorem Band.boundary_gate (g : Band H K z) (dual : Twice H)
    (low : ∀ i, T i → H.degree (z i) ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (single : Single H (Support K z T) U)
    (gone : ∀ i, ¬T i → z i ∉ U)
    (l : AtRisk H (Support K z T) U (z a))
    (e : H.Adj (z a) v) (f : H.Adj v (z b)) (dead : v ∉ U) (out : v ∉ K) :
    ∃ t, Near a t ∧ Near b t ∧ z t = v := by
  have ta := g.pinned.mp l.1.2
  obtain ⟨i,j,n,p,q,x,y⟩ := sides a ta
  obtain ⟨t,h,rfl⟩ := g.rim_loss dual single (low _ ta) l.2 (pins a ta)
    (fun _ m w => port_iff.mp (sub w) m) ⟨i,j,n,p,q,gone i x,gone j y⟩ e dead out
  exact ⟨t,h,ind b t f.symm,rfl⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
