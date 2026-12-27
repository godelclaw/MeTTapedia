import MettapediaFourColor.LocalPortFloodFreeLoss

/-!
# Both ends charge the same two adjacent losses
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {S : Set W} {U : Finset W} {a b i j v : W}

theorem Bill.on_flank (l : Bill H U v a i) (r : Bill H U v b j)
    (h : Stalled H S U) (m : v ∈ U) (off : v ∉ S) (low : H.degree v ≤ 7)
    (u : Pin S U a) (w : Pin S U b) (n : a ≠ b) (far : ¬H.Adj a j) :
    ∃ x, PairLoss H U v i x ∧ H.Adj i x := by
  apply l.resolve_left
  rintro ⟨e,x,y,p,s,t⟩
  rcases r with ⟨f,_⟩|⟨z,q,_⟩
  · exact n (p.one_anchor h m off low u w e f)
  rcases p.fixed h m off low q.2.1 q.2.2.2.1 with rfl|rfl
  · exact far s
  exact far t

theorem Bill.adjacent (l : Bill H U v a i) (r : Bill H U v b j)
    (h : Stalled H S U) (m : v ∈ U) (off : v ∉ S) (low : H.degree v ≤ 7)
    (u : Pin S U a) (w : Pin S U b) (n : a ≠ b) (d : i ≠ j)
    (e : ¬H.Adj a j) (f : ¬H.Adj b i) : PairLoss H U v i j ∧ H.Adj i j := by
  obtain ⟨x,p,t⟩ := l.on_flank r h m off low u w n e
  obtain ⟨y,q,_⟩ := r.on_flank l h m off low w u n.symm f
  rcases p.fixed h m off low q.2.1 q.2.2.2.1 with k|rfl
  · exact (d k.symm).elim
  exact ⟨p,t⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
