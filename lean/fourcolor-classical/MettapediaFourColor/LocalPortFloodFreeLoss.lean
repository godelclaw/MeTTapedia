import MettapediaFourColor.LocalPortFloodContactLoss

/-!
# Following a free side all the way to the only seven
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

theorem Band.free_loss (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (low : H.degree (z a) ≤ 6) (solo : Solo H z v)
    (risk : AtRisk H S₀ U (z a)) (flank : Near a i)
    (alone : ∀ b, AtRisk H S₀ U (z b) → Near b i → b = a) :
    v ∈ U ∧ v ∉ S₀ ∧ Bill H U v (z a) (z i) := by
  by_cases live : OpenAt H B₀ U (z a)
  case neg =>
    obtain ⟨m,o,t⟩ := solo.exposed h dual apart risk live
    exact ⟨m,o,.inl t⟩
  have ta := g.pinned.mp risk.1.2
  obtain ⟨l,r,ne,left,right,x,y⟩ := sides a ta
  have go (v) (avoid : v = z a ∨ v ∉ U ∧ OpenAt H S₀ U v) :
      ∃ j, Near a j ∧ z j ≠ v ∧ Reach H U (z j) ∧ OpenAt H S₀ U (z j) := by
    obtain ⟨w,e,n,d,o⟩ := risk.crossing row apart entry avoid
    obtain ⟨t,u,rfl⟩ := g.rim_loss dual watch_loss low live
      (pins a ta) (fun _ m w => port_iff.mp (sub w) m)
      ⟨l,r,ne,left,right,gone l x,gone r y⟩ e d.1 (fun hw => quiet w hw o)
    exact ⟨t,u,n,d,o⟩
  obtain ⟨j,f,_,d,o⟩ := go (z a) (.inl rfl)
  obtain ⟨k',q,n,d',o'⟩ := go (z j) (.inr ⟨d.1,o⟩)
  obtain ⟨m,t⟩ : Reach H U (z i) ∧ OpenAt H S₀ U (z i) := by
    rcases flank.pair f q (fun e => n (congrArg z e.symm)) with rfl|rfl
    · exact ⟨d,o⟩
    exact ⟨d',o'⟩
  have one (w) (risk : AtRisk H S₀ U w) (adj : H.Adj (z i) w) : w = z a := by
    obtain ⟨j,_,rfl⟩ := unpin (show Pin S₀ (Ports K) w from ⟨sub risk.1.1,risk.1.2⟩)
    exact congrArg z (alone j risk (ind j i adj.symm))
  obtain ⟨w,q,m',off,l,e⟩ := m.contacts row t risk.1 one
  obtain rfl := solo.2 i w l.2.1.symm (l.high h m' off)
  exact ⟨m',off,.inr ⟨q,l,e⟩⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
