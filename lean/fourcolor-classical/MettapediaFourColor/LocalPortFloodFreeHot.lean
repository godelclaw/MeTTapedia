import MettapediaFourColor.LocalPortFloodOnePin

/-!
# An unshared flank needs a large face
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
local notation "S₀" => Support K z T
local notation "B₀" => watch H S₀ U

omit [NeZero k] [Fintype W] in
theorem Stalled.ordinary (h : Stalled H S₀ U)
    (gone : ∀ i, ¬T i → z i ∉ U) (cold : ¬Hot H z a)
    (o : OpenAt H S₀ U (z a)) : OpenAt H B₀ U (z a) := by
  obtain ⟨j,f,m,l⟩ := o
  exact ⟨j,f,m,fun t => l (h.guarded gone cold f ⟨m,t⟩)⟩

theorem Band.free_hot_of_cold (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → ¬Hot H z i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (risk : AtRisk H S₀ U (z a)) (flank : Near a i)
    (alone : ∀ b, AtRisk H S₀ U (z b) → Near b i → b = a) :
    Hot H z a ∨ Hot H z i := by
  by_contra! no
  have ta := g.pinned.mp risk.1.2
  obtain ⟨l,r,ne,left,right,x,y⟩ := sides a ta
  have low : H.degree (z a) ≤ 6 := by
    by_contra! hi
    exact no.1 (.inl hi)
  have go (v) (avoid : v = z a ∨ v ∉ U ∧ OpenAt H S₀ U v) :
      ∃ j, Near a j ∧ z j ≠ v ∧ Reach H U (z j) ∧ OpenAt H S₀ U (z j) := by
    obtain ⟨w,e,n,d,o⟩ := risk.crossing row apart entry avoid
    obtain ⟨t,u,rfl⟩ := g.rim_loss dual watch_loss low (h.ordinary gone no.1 risk.2)
      (pins a ta no.1) (fun _ m w => port_iff.mp (sub w) m)
      ⟨l,r,ne,left,right,gone l x,gone r y⟩ e d.1 (fun hw => quiet w hw o)
    exact ⟨t,u,n,d,o⟩
  obtain ⟨j,f,_,d,o⟩ := go (z a) (.inl rfl)
  obtain ⟨k',q,n,d',o'⟩ := go (z j) (.inr ⟨d.1,o⟩)
  obtain ⟨m,t⟩ : Reach H U (z i) ∧ OpenAt H S₀ U (z i) := by
    rcases flank.pair f q (fun e => n (congrArg z e.symm)) with rfl|rfl
    · exact ⟨d,o⟩
    exact ⟨d',o'⟩
  obtain ⟨c,edge,neq,p,b⟩ := m.forward (a := z a) row watch_loss (h.ordinary gone no.2 t)
    (fun _ => .inl risk.1.2) (fun _ dead _ eq => dead (eq.symm ▸ risk.1.1))
  have pin : Pin S₀ U c := ⟨p.1,h.guarded gone no.2 edge p⟩
  obtain ⟨w,_,rfl⟩ := unpin (show Pin S₀ (Ports K) c from ⟨sub pin.1,pin.2⟩)
  obtain ⟨u,e,v,l⟩ := b
  exact neq (congrArg z (alone w ⟨pin,u,e,v,fun r => l (.inl r)⟩ (ind w i edge.symm)))

theorem Band.free_hot (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (risk : AtRisk H S₀ U (z a)) (flank : Near a i)
    (alone : ∀ b, AtRisk H S₀ U (z b) → Near b i → b = a) :
    Hot H z a ∨ Hot H z i :=
  g.free_hot_of_cold row dual ind (fun i a _ => pins i a) sides sub h gone apart entry
    quiet risk flank alone

end Flood

end
end FourColor.Augment.Local.Port.Height
