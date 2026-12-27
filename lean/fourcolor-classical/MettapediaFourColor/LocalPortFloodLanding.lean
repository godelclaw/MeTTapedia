import MettapediaFourColor.LocalPortFloodOppositeEscape

/-!
# Two distinct contacts in addition to two distinct gateways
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

/-- A contact either touches a directly or is visible through a neighbour.
For a protected endpoint that intermediate site must touch the hole. -/
def Landing (H : SimpleGraph W) (S : Set W) (Y X : Finset W) (a b : W) :=
  b ≠ a ∧ ((H.Adj a b ∧ (Pin S Y b ∨ b ∈ X)) ∨
    ∃ i ∈ Y, H.Adj a i ∧ H.Adj i b ∧ ((Pin S Y b ∧ Border H Y i) ∨ b ∈ X))

def Fort (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y X : Finset W) :=
  Barricade H S Y X ∧ ∀ a ∈ X,
    ∃ b c, b ≠ c ∧ Landing H S Y X a b ∧ Landing H S Y X a c

theorem land_twice (row : Around H) (side : Sides H) (sq : Square H) (broad : Broad H U)
    (sub : U ⊆ Y) (quiet : ∀ i, i ∉ Y → ¬OpenAt H S U i)
    (tight : Tight H S Y U) (t : Block H S U a) (many : Many H U a)
    (list : ∀ v, Block H S U v → v ∈ X) :
    ∃ b c, b ≠ c ∧ Landing H S Y X a b ∧ Landing H S Y X a c := by
  by_contra no
  obtain ⟨b,live,only⟩ : ∃ b ∈ U, ∀ v ∈ U, Landing H S Y X a v → v = b := by
    by_cases e : ∃ b ∈ U, Landing H S Y X a b
    · obtain ⟨b,m,r⟩ := e
      exact ⟨b,m,fun v _ l => Classical.byContradiction fun n => no ⟨v,b,n,l,r⟩⟩
    exact ⟨a,t.1,fun v m l => (e ⟨v,m,l⟩).elim⟩
  apply two_endpoints row side sq broad t many live
  constructor
  · rintro j e ⟨m,l⟩
    exact only _ m ⟨e.ne.symm,.inl ⟨e,l.imp (fun h => ⟨sub m,h⟩) (list j)⟩⟩
  rintro i e d v f ⟨⟨m,l⟩,o⟩
  by_cases q : v = a
  · exact .inl q
  have p : i ∈ Y := Classical.byContradiction fun h => quiet i h ⟨a,e.symm,t.1,t.2.1⟩
  refine .inr (only v m ⟨q,.inr ⟨i,p,e,f,?_⟩⟩)
  rcases l with pin|block
  · exact .inl ⟨⟨sub m,pin⟩,tight v ⟨sub m,pin⟩ o i p f.symm d⟩
  exact .inr (list v block)

end Flood

end
end FourColor.Augment.Local.Port.Height
