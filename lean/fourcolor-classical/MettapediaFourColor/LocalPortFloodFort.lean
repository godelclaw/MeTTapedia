import MettapediaFourColor.LocalPortFloodLanding

/-!
# How failure of the frontier argument forces a physical obstruction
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

variable [H.LocallyFinite] [Fintype W]

theorem loss_or_bank_fort (row : Around H) (side : Sides H) (sq : Square H)
    (sub : bank H U ⊆ Y) (hard : Stalled H S U)
    (quiet : ∀ i, i ∉ Y → ¬OpenAt H S (bank H U) i)
    (tight : Tight H S Y (bank H U)) :
    Single H S (bank H U) ∨ ∃ X ⊆ bank H U, Fort H S Y X := by
  classical
  by_cases none : ¬∃ i, Block H S (bank H U) i
  · left
    intro i m n j k e f x y
    by_contra off
    exact none ⟨i,m,n,j,k,off,e,f,x,y⟩
  obtain ⟨b,t⟩ := not_not.mp none
  let X := Finset.univ.filter (Block H S (bank H U))
  have mem {i} : i ∈ X ↔ Block H S (bank H U) i := by simp [X]
  right
  refine ⟨X,fun _ n => (mem.mp n).1,⟨⟨b,mem.mpr t⟩,?_⟩,?_⟩
  · intro a m
    have p := mem.mp m
    obtain ⟨size,many⟩ := p.bank_large hard
    refine ⟨sub p.1,p.2.1,size,?_⟩
    obtain ⟨v,h,r,_⟩ := many a
    have step (d) (avoid : d = a ∨ d ∉ bank H U) :
        ∃ i, i ≠ d ∧ i ∉ bank H U ∧ ExitVia H S Y X a i := by
      obtain ⟨i,n,e,k,w,g,u,⟨l,s⟩,why⟩ := p.leads row
        (fun _ => broad_bank.next) ⟨v,r,h⟩ avoid
      have y : i ∈ Y := Classical.byContradiction fun o => quiet i o ⟨a,e.symm,p.1,p.2.1⟩
      refine ⟨i,n,k,y,e,w,g,u,?_⟩
      rcases s with f|f
      · have pin : Pin S Y w := ⟨sub l,f⟩
        exact .inl ⟨pin,why.imp_right fun o => tight w pin o i y g.symm k⟩
      exact .inr (mem.mpr f)
    obtain ⟨i,_,x,f⟩ := step a (.inl rfl)
    obtain ⟨j,n,_,g⟩ := step i (.inr x)
    exact ⟨j,i,n,g,f⟩
  intro a m
  have p := mem.mp m
  exact land_twice row side sq broad_bank sub quiet tight p (p.bank_large hard).2
    (fun _ => mem.mpr)

theorem loss_or_fort (row : Around H) (side : Sides H) (sq : Square H)
    (sub : bank H U ⊆ Y) (hard : Stalled H S U)
    (quiet : ∀ i, i ∉ Y → ¬OpenAt H S (bank H U) i)
    (tight : Tight H S Y (bank H U)) :
    Single H S (bank H U) ∨ ∃ X, Fort H S Y X := by
  exact (loss_or_bank_fort row side sq sub hard quiet tight).imp_right
    fun ⟨X,_,f⟩ => ⟨X,f⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
