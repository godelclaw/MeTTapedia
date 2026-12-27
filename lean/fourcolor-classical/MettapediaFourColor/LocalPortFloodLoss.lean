import MettapediaFourColor.LocalPortFloodDense

/-!
# When one more vertex can take the common name
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {S : Set W} {U Y : Finset W} {a : W}

omit [H.LocallyFinite] in
/-- A surviving ordinary neighbour forces at least two surviving
neighbours. Both triangles on an edge count. -/
theorem two_left (dual : Twice H) (single : Single H S U) (t : OpenAt H S U a) :
    ∃ i j, i ≠ j ∧ i ∈ U ∧ j ∈ U ∧ H.Adj a i ∧ H.Adj a j := by
  obtain ⟨i,e,m,o⟩ := t
  obtain ⟨u,v,n,h,b,k,c⟩ := dual e
  by_cases w : u ∈ U
  · exact ⟨i,u,b.ne,m,w,e,h⟩
  exact ⟨i,v,c.ne,m,Classical.byContradiction (fun q =>
    n (single i m o u v b c w q)),e,k⟩

/-- Count four distinct losses at a vertex of degree five. -/
theorem unexposed (dual : Twice H) (single : Single H S U) (small : H.degree a ≤ 5)
    (loss : Fin 4 → W) (inj : Function.Injective loss) (edge : ∀ i, H.Adj a (loss i))
    (dead : ∀ i, loss i ∉ U) : ¬OpenAt H S U a := by
  classical
  intro t
  obtain ⟨i,j,n,x,y,h,k⟩ := two_left dual single t
  let L := Finset.univ.image loss
  have off {v} (m : v ∈ U) : v ∉ L := by
    intro q
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp q
    exact dead b m
  have sub : insert i (insert j L) ⊆ H.neighborFinset a := by
    intro v r
    apply (mem_neighborFinset _ _ _).mpr
    rcases Finset.mem_insert.mp r with rfl|e
    · exact h
    rcases Finset.mem_insert.mp e with rfl|f
    · exact k
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp f
    exact edge _
  have bound := (Finset.card_le_card sub).trans
    ((card_neighborFinset_eq_degree H a).le.trans small)
  rw [Finset.card_insert_of_notMem (by simp [n,off x]),
    Finset.card_insert_of_notMem (off y),show L.card = 4 by
      unfold L
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]] at bound
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
