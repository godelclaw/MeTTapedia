import MettapediaFourColor.LocalPortFloodPass

/-!
# Local control of losses along the rim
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


/-- Treat further vertices as protected in the propagation argument.
This does not impose any equality on their colours. On neighbours
of the rim the only protection allowed is the original one. -/
def Trusted (H : SimpleGraph W) (S B : Set W) (U : Finset W) (z : Fin k → W) :=
  S ⊆ B ∧ Single H B U ∧ ∀ i w, H.Adj (z i) w → Pin B U w → w ∈ S

variable {B : Set W}

omit [NeZero k] [H.LocallyFinite] [Fintype W] in
theorem Trusted.openAt (h : Trusted H S B U z) (e : OpenAt H S U (z a)) :
    OpenAt H B U (z a) := by
  obtain ⟨j,f,m,l⟩ := e
  exact ⟨j,f,m,fun t => l (h.2.2 _ _ f ⟨m,t⟩)⟩

theorem Band.forward_rim (g : Band H K z) (row : Around H) (dual : Twice H)
    (low : ∀ i, T i → H.degree (z i) ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (localLoss : Trusted H (Support K z T) B U z)
    (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H (Support K z T) U) (entry : Entry H (Support K z T) U)
    (quiet : ∀ i ∈ K, ¬OpenAt H (Support K z T) U i)
    (risk : AtRisk H (Support K z T) U (z a))
    (avoid : v = z a ∨ v ∉ U ∧ OpenAt H (Support K z T) U v) :
    ∃ j b, z j ≠ v ∧ (z j ∉ U ∧ OpenAt H (Support K z T) U (z j)) ∧
      Near a j ∧ Near b j ∧ z b ≠ z a ∧ AtRisk H (Support K z T) U (z b) := by
  obtain ⟨w,e,n,d,o⟩ := risk.crossing row apart entry avoid
  have ta := g.pinned.mp risk.1.2
  obtain ⟨i,j,f,h,k,x,y⟩ := sides a ta
  obtain ⟨l,u,rfl⟩ := g.rim_loss dual localLoss.2.1 (low _ ta)
    (localLoss.openAt risk.2) (pins a ta)
    (fun _ m w => port_iff.mp (sub w) m) ⟨i,j,f,h,k,gone i x,gone j y⟩
    e d.1 (fun hw => quiet w hw o)
  obtain ⟨c,edge,ne,p,b⟩ := d.forward (a := z a) row localLoss.2.1
    (localLoss.openAt o) (fun _ => localLoss.1 risk.1.2)
    (fun _ m _ eq => m (eq.symm ▸ risk.1.1))
  have pin : Pin (Support K z T) U c := ⟨p.1,localLoss.2.2 l c edge p⟩
  obtain ⟨r,_,rfl⟩ := unpin (show Pin (Support K z T) (Ports K) c from ⟨sub pin.1,pin.2⟩)
  obtain ⟨t,g',m,w⟩ := b
  exact ⟨l,r,n,⟨d.1,o⟩,u,ind r l edge.symm,ne,pin,t,g',m,fun q => w (localLoss.1 q)⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
