import MettapediaFourColor.LocalPortFloodPressureGain

/-!
# At most one live neighbour apart from a specified contact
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
  {a b i j o : Fin k} {r s t v w : W} {U Y : Finset W} {S : Set W}


def OneOther (H : SimpleGraph W) (U : Finset W) (a v : W) :=
  ∀ i j, H.Adj a i → H.Adj a j → i ∈ U → j ∈ U → i ≠ v → j ≠ v → i = j

theorem OneOther.represent (f : OneOther H U r v) :
    ∃ t, ∀ i, H.Adj r i → i ∈ U → i = v ∨ i = t := by
  by_cases h : ∃ t, H.Adj r t ∧ t ∈ U ∧ t ≠ v
  · obtain ⟨t,e,m,n⟩ := h
    exact ⟨t,fun _ l b => or_iff_not_imp_left.mpr fun k => f _ _ l e b m k n⟩
  exact ⟨v,fun i l m => .inl (Classical.byContradiction fun n => h ⟨i,l,m,n⟩)⟩

theorem four_spent [H.LocallyFinite] (low : H.degree r ≤ 6)
    (loss : Fin 4 → W) (inj : Function.Injective loss) (edge : ∀ i, H.Adj r (loss i))
    (dead : ∀ i, loss i ∉ U) (adj : H.Adj r v) (off : ∀ i, loss i ≠ v) :
    OneOther H U r v := by
  classical
  intro i j h m x y iv jv
  by_contra n
  let L := Finset.univ.image loss
  have away {t} (a : t ∈ U) : t ∉ L := by
    rintro e
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp e
    exact dead u a
  have nv : v ∉ L := by
    intro e
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp e
    exact off t eq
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
  rw [Finset.card_insert_of_notMem (by simp [iv.symm,jv.symm,nv]),
    Finset.card_insert_of_notMem (by simp [n,away x]),
    Finset.card_insert_of_notMem (away y),show L.card = 4 by
      unfold L
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]] at small
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
