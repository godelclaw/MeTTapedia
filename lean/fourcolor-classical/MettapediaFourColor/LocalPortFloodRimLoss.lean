import MettapediaFourColor.LocalPortFloodSaturated

/-!
# At an exposed seam every exterior loss lies along the perimeter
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
variable [H.LocallyFinite]

theorem Band.rim_loss (g : Band H K z) (dual : Twice H) (single : Single H S U)
    (low : H.degree (z a) ≤ 6) (ex : OpenAt H S U (z a))
    (pin : Double H K (z a)) (gone : ∀ i ∈ K, i ∉ U)
    (pair : ∃ i j, i ≠ j ∧ Near a i ∧ Near a j ∧ z i ∉ U ∧ z j ∉ U)
    (edge : H.Adj (z a) v) (off : v ∉ U) (out : v ∉ K) :
    ∃ t, Near a t ∧ z t = v := by
  obtain ⟨i,u,j,m,n,e,f⟩ := pin
  obtain ⟨l,r,ne,h,k,x,y⟩ := pair
  have bi : z l ≠ i := fun t => g.outer l (t.symm ▸ u)
  have bj : z l ≠ j := fun t => g.outer l (t.symm ▸ m)
  have ci : z r ≠ i := fun t => g.outer r (t.symm ▸ u)
  have cj : z r ≠ j := fun t => g.outer r (t.symm ▸ m)
  have bc := g.inj.ne ne
  let L : Fin 4 → W := ![i,j,z l,z r]
  have inj : Function.Injective L := by
    intro b c eq
    fin_cases b <;> fin_cases c <;> simp_all [L]
  have adj (p) : H.Adj (z a) (L p) := by
    fin_cases p
    · exact e.symm
    · exact f.symm
    · exact g.edge h
    exact g.edge k
  have dead (p) : L p ∉ U := by
    fin_cases p
    · exact gone i u
    · exact gone j m
    · exact x
    exact y
  obtain ⟨t,rfl⟩ := saturated dual single low ex L inj adj dead edge off
  fin_cases t
  · exact (out u).elim
  · exact (out m).elim
  · exact ⟨l,h,rfl⟩
  exact ⟨r,k,rfl⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
