import MettapediaFourColor.LocalPortFloodDistinct

/-!
# An exposed degree-six vertex has room for only four losses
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

theorem saturated (dual : Twice H) (single : Single H S U) (low : H.degree r ≤ 6)
    (openAt : OpenAt H S U r)
    (loss : Fin 4 → W) (inj : Function.Injective loss) (edge : ∀ i, H.Adj r (loss i))
    (dead : ∀ i, loss i ∉ U) (adj : H.Adj r v) (off : v ∉ U) : ∃ t, loss t = v := by
  classical
  obtain ⟨i,j,n,x,y,h,m⟩ := two_left dual single openAt
  let L := Finset.univ.image loss
  have away {t} (a : t ∈ U) : t ∉ L := by
    rintro e
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp e
    exact dead u a
  by_contra absent
  have nv : v ∉ L := fun e => by
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp e
    exact absent ⟨t,eq⟩
  have sub : insert v (insert i (insert j L)) ⊆ H.neighborFinset r := by
    intro w e
    apply (mem_neighborFinset _ _ _).mpr
    rcases Finset.mem_insert.mp e with rfl|e
    · exact adj
    rcases Finset.mem_insert.mp e with rfl|e
    · exact h
    rcases Finset.mem_insert.mp e with rfl|e
    · exact m
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp e
    exact edge _
  have small := (Finset.card_le_card sub).trans
    ((card_neighborFinset_eq_degree H r).le.trans low)
  have vi : v ≠ i := fun e => off (e.symm ▸ x)
  have vj : v ≠ j := fun e => off (e.symm ▸ y)
  rw [Finset.card_insert_of_notMem (by simp [vi,vj,nv]),
    Finset.card_insert_of_notMem (by simp [n,away x]),
    Finset.card_insert_of_notMem (away y),show L.card = 4 by
      unfold L
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]] at small
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
