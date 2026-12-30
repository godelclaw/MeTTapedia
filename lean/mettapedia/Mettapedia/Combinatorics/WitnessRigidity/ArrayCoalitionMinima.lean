import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCube

/-!
# All optimal designs have the same weight and no underfilled rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}


structure Minimum (V : Finset (Finset I)) : Prop where
  cover : CoverTwo V
  cap : ∀ T ∈ V, T.card ≤ 4
  least : ∀ W : Finset (Finset I), CoverTwo W → (∀ T ∈ W, T.card ≤ 4) → V.card ≤ W.card

theorem Family.minimal (C : Family I I) (a : I → Bool) : Minimum (C.tests a) :=
  ⟨(C.valid a).pairs,fun T ht => ((C.valid a).rows T ht).le,
    fun _ hw hu => (C.valid a).minimum hw hu⟩

theorem Minimum.tight (h : Minimum V) (C : Family I I) : Tight V C.weight := by
  let c : I → Bool := fun _ => false
  have hc := C.valid c
  have hb := h.least _ hc.pairs fun _ ht => (hc.rows _ ht).le
  have hl := (Nat.mul_le_mul_left 4 hb).trans hc.total.le
  refine ⟨h.cover,?_,hc.size,hl⟩
  have hu := under V h.cap
  have hd := over (d := C.weight) V (by rw [← hc.base_eq]; exact mandatory h.cover (by decide : 2 ≤ 4) h.cap)
  have he : shortTests V 4 = ∅ := card_eq_zero.mp (by omega)
  intro T ht
  apply le_antisymm (h.cap T ht) (le_of_not_gt ?_)
  intro hlt
  have hf : (⟨T,ht⟩ : ↥V) ∈ shortTests V 4 := mem_filter.mpr ⟨mem_univ _,hlt⟩
  rw [he] at hf
  contradiction

theorem Minimum.array (h : Minimum V) (C : Family I I) :
    ArrayCovers V 2 := by
  have hc := C.valid fun _ => false
  have he : V.card = (C.tests fun _ => false).card :=
    le_antisymm (h.least _ hc.pairs (fun _ hx => (hc.rows _ hx).le))
      (hc.minimum h.cover h.cap)
  have hs : slack (Fintype.card I) V.card 4 = 0 := by
    rw [slack,hc.base_eq,he,hc.total,Nat.sub_self]
  have hn := hc.size
  have hd := hc.large
  apply automatic h.cover (by decide : 2 ≤ 4) h.cap (by omega)
  · rw [hc.base_eq,hs]
    omega
  rw [hc.base_eq,hs,he]
  have := hc.total
  nlinarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
