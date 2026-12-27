import MettapediaFourColor.LocalPortFloodAdjacentEscape

/-!
# Opposite contacts would isolate two deletions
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

/-- If the two possible endpoints meet the same adjacent deletions
i and d, walking around i past a, d and b precludes any further loss. -/
theorem Change.lone (c : Change H U a i j) (row : Around H) (side : Sides H)
    (single : Single H S U) (only : Alone H S U a b)
    (left : a ∈ U) (right : b ∈ U) (off : j ≠ b) (dead : d ∉ U)
    (ad : H.Adj a d) (id : H.Adj i d) (db : H.Adj d b)
    (edge : H.Adj i w) (x : w ∉ U) : w = d := by
  let T := insert b (insert d ({a} : Set W))
  have p := (row.first i a).add side c.1.symm ad (Set.mem_singleton _)
  have path : Passage H i T := p.add side id db (.inl rfl)
  have jd : j ≠ d := fun h => dead (h ▸ c.2.2.2.2)
  have leave : j ∉ T := fun h => h.elim off (fun k => k.elim jd c.2.1.ne.symm)
  have guard (v) (e : H.Adj i v) (o : AtRisk H S U v) : v ∈ T := by
    rcases only.2 _ c.1 c.2.2.2.1 _ e o with rfl|rfl
    · exact .inr (.inr rfl)
    exact .inl rfl
  have h := path.cross single c.2.2.2.1 c.2.2.1 c.2.2.2.2
    (c.free only off) leave guard edge x
  rcases h with l|l|l
  · exact (x (l.symm ▸ right)).elim
  · exact l
  exact (x ((Set.mem_singleton_iff.mp l).symm ▸ left)).elim

theorem two_endpoints (row : Around H) (side : Sides H) (sq : Square H)
    (broad : Broad H U) (t : Block H S U a) (many : Many H U a)
    (live : b ∈ U) : ¬ Alone H (watch H S U) U a b := by
  intro only
  have apart := adjacent_escape row side broad t many live only
  have pin : Pin (watch H S U) U a := ⟨t.1,.inr t⟩
  obtain ⟨i,j,c,_,off⟩ := t.change row many b
  obtain ⟨d,k,f,ne,_⟩ := t.change row many i
  have away : k ≠ b := fun h => apart (h ▸ f.2.1)
  obtain ⟨diff,ib⟩ := c.across only off row watch_loss broad pin
  have db := (f.across only away row watch_loss broad pin).2
  have id := (sq c.1 ib db.symm f.1.symm diff.symm ne.symm).resolve_left apart
  rcases broad.third c.2.2.2.1 d with ⟨w,x,e,n⟩|⟨w,x,e,n⟩
  · exact n (c.lone row side watch_loss only t.1 live off f.2.2.2.1 f.1 id db e x)
  exact n (f.lone row side watch_loss only t.1 live away c.2.2.2.1 c.1 id.symm ib e x)

end Flood

end
end FourColor.Augment.Local.Port.Height
