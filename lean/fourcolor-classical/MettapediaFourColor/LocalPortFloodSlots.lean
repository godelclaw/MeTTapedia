import MettapediaFourColor.LocalPortFloodShift

/-!
# Four representatives suffice for the next vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {z : Fin k → W} {x : W}

omit [NeZero k] in
theorem positions {T : Finset W} (size : T.card = 4) (f : ∀ i ∈ T, ∃ j, z j = i) :
    ∃ r : Fin 4 ↪o Fin k, ∀ i ∈ T, ∃ j, z (r j) = i := by
  classical
  choose v h using fun i : T => f i.1 i.2
  have inj : Function.Injective v := fun i j e =>
    Subtype.ext ((h i).symm.trans ((congrArg z e).trans (h j)))
  let R := Finset.univ.image v
  have s : R.card = 4 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,size]
  refine ⟨R.orderEmbOfFin s,fun i hi => ?_⟩
  let t : T := ⟨i,hi⟩
  have m : v t ∈ Set.range (R.orderEmbOfFin s) := by
    rw [R.range_orderEmbOfFin s]
    exact Finset.mem_image_of_mem v (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := m
  exact ⟨j,by rw [hj,h]⟩

theorem spare (pl : PlanarCuts J z) (p : W → Ink) (T : Finset W) (small : T.card ≤ 4)
    (cover : ∀ i ∈ T, ∃ j, z j = i) :
    ∃ q, Preserves J p q ∧ ∃ c : Ink, ∀ i ∈ T, q i ≠ c := by
  by_cases e : ∃ c : Ink, ∀ i ∈ T, p i ≠ c
  · exact ⟨p,.refl,e⟩
  push Not at e
  have eq : T.image p = Finset.univ := by
    ext i
    exact iff_of_true (Finset.mem_image.mpr (e i)) (Finset.mem_univ _)
  have size := Finset.card_image_le (s := T) (f := p)
  rw [eq,Finset.card_univ,show Fintype.card Ink = 4 by decide] at size
  obtain ⟨r,h⟩ := positions (small.antisymm size) cover
  obtain ⟨q,a,c,t⟩ := release (p := p) pl (r.strictMono (show (0:Fin 4) < 1 by decide))
    (r.strictMono (show (1:Fin 4) < 2 by decide)) (r.strictMono (show (2:Fin 4) < 3 by decide))
  refine ⟨q,a,c,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := h i hi
  fin_cases j
  · exact t.1
  · exact t.2.1
  · exact t.2.2.1
  exact t.2.2.2

end Flood

end
end FourColor.Augment.Local.Port.Height
