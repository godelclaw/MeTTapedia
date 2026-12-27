import MettapediaFourColor.LocalPortFloodSharedColour

/-!
# Propagation away from the single large neighbour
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
  {a b i j o : Fin k} {r s t v w : W} {U Y : Finset W} {S : Set W}


variable [H.LocallyFinite]

theorem Stalled.low_watch (h : Stalled H S U) (low : H.degree v ≤ 6)
    (live : Pin (watch H S U) U v) : v ∈ S := by
  rcases live with ⟨m,l|⟨_,off,x,y,n,f,g,d,b⟩⟩
  · exact l
  exact (h v m off (two low d f n.symm g (.inl b))).elim

theorem Stalled.low_ordinary (h : Stalled H S U) (low : ∀ i, H.Adj r i → H.degree i ≤ 6)
    (o : OpenAt H S U r) : OpenAt H (watch H S U) U r := by
  obtain ⟨i,e,m,f⟩ := o
  exact ⟨i,e,m,fun t => f (h.low_watch (low _ e) ⟨m,t⟩)⟩

theorem Stalled.live_pair (h : Stalled H S U) (dual : Twice H)
    (low : ∀ i, H.Adj r i → H.degree i ≤ 6) (o : OpenAt H S U r)
    (small : OneOther H U r v) (gone : v ∉ U) : False := by
  obtain ⟨i,j,n,x,y,l,m⟩ := two_left dual watch_loss (h.low_ordinary low o)
  exact n (small _ _ l m x y (fun e => gone (e ▸ x)) (fun e => gone (e ▸ y)))

theorem Stalled.free_flank (h : Stalled H S U) (row : Around H)
    (low : ∀ i, H.Adj r i → H.degree i ≤ 6) (gone : Reach H U r)
    (pin : Pin S U v) (free : ∀ i, H.Adj r i → AtRisk H S U i → i = v) :
    ¬OpenAt H S U r := by
  intro o
  obtain ⟨w,e,n,p,j,a,u,g⟩ := gone.forward (a := v) row watch_loss (h.low_ordinary low o)
    (fun _ => .inl pin.2) (fun _ dead _ eq => dead (eq.symm ▸ pin.1))
  exact n (free _ e ⟨⟨p.1,h.low_watch (low _ e) p⟩,j,a,u,fun m => g (.inl m)⟩)

end Flood

end
end FourColor.Augment.Local.Port.Height
