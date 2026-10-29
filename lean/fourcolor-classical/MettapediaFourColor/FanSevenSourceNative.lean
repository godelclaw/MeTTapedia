import MettapediaFourColor.FanSevenSourceRepair
import MettapediaFourColor.FanAllMiddleNative

/-!
# Native consumers of complete degree-seven source coverage

The entire admitted source relation is consumed on the existing three
fan exteriors and the pole exterior. No particular source colouring or
successful exchange is required by these consumers. Their native graphs
and spherical collars are retained exactly.
-/

namespace FourColor.FanSevenSourceNative

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

theorem consumer (j : Fin 3) (C : (FanMixedPairNative.exterior j).Coloring Color)
    (hub : Color)
    (ha : C (FanMixedPairNative.port j 0) ≠ hub)
    (hb : C (FanMixedPairNative.port j 1) ≠ hub)
    (hc : C (FanMixedPairNative.port j 2) ≠ hub)
    (hh : ∀ i, C (FanMixedPairNative.port j (hats i)) = hub)
    (hq : ∀ i, C (FanMixedPairNative.port j (frees i)) ≠ hub) :
    ∃ D : (FanMixedPairNative.exterior j).Coloring Color, ∃ h : History C D,
      h.length ≤ 6 ∧ ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ v, F (FanMixedPairNative.encode j (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanSevenSourceRepair.repair (FanMixedPairNative.collar j)
    (FanMixedPairNative.cone_cyclic j) (FanMixedPairNative.cone_connected j)
    (FanMixedPairNative.cone_planar j)
    ((by decide +kernel : ∀ j i, (FanMixedPairNative.exterior j).Adj
      (FanMixedPairNative.port j i) (FanMixedPairNative.port j (i+1))) j)
    C hub ha hb hc hh hq
  let e := FanMixedPairNative.iso j
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

theorem pole_consumer (C : FanAllMiddleNative.Pole.exterior.Coloring Color) (hub : Color)
    (ha : C (FanAllMiddleNative.Pole.port 0) ≠ hub)
    (hb : C (FanAllMiddleNative.Pole.port 1) ≠ hub)
    (hc : C (FanAllMiddleNative.Pole.port 2) ≠ hub)
    (hh : ∀ i, C (FanAllMiddleNative.Pole.port (hats i)) = hub)
    (hq : ∀ i, C (FanAllMiddleNative.Pole.port (frees i)) ≠ hub) :
    ∃ D : FanAllMiddleNative.Pole.exterior.Coloring Color, ∃ h : History C D,
      h.length ≤ 6 ∧ ∃ F : FanAllMiddleNative.Pole.native.Coloring Color,
        ∀ v, F (FanAllMiddleNative.Pole.encode (.inl v)) = D v := by
  obtain ⟨D,h,len,F,same⟩ := FanSevenSourceRepair.repair FanAllMiddleNative.Pole.collar
    FanAllMiddleNative.Pole.cone_cyclic FanAllMiddleNative.Pole.cone_connected
    FanAllMiddleNative.Pole.cone_planar (by decide +kernel) C hub ha hb hc hh hq
  let e := FanAllMiddleNative.Pole.iso
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  change F (e.symm (e (.inl v))) = D v
  rw [e.symm_apply_apply]
  exact same v

/-- An actual admitted field on every displayed mixed exterior. -/
theorem mixed_controls (j : Fin 3) :
    ∃ D : (FanMixedPairNative.exterior j).Coloring Color,
      ∃ h : History (FanMixedPairNative.initial j) D,
      h.length ≤ 6 ∧ ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ v, F (FanMixedPairNative.encode j (.inl v)) = D v := by
  apply consumer j (FanMixedPairNative.initial j) c0
  · rw [FanMixedPairNative.initial_boundary]
    decide
  · rw [FanMixedPairNative.initial_boundary]
    decide
  · rw [FanMixedPairNative.initial_boundary]
    decide
  · intro i
    fin_cases i <;> rw [FanMixedPairNative.initial_boundary] <;> decide
  · intro i
    fin_cases i <;> rw [FanMixedPairNative.initial_boundary] <;> decide

theorem pole_control :
    ∃ D : FanAllMiddleNative.Pole.exterior.Coloring Color,
      ∃ h : History FanAllMiddleNative.Pole.initial D,
      h.length ≤ 6 ∧ ∃ F : FanAllMiddleNative.Pole.native.Coloring Color,
        ∀ v, F (FanAllMiddleNative.Pole.encode (.inl v)) = D v := by
  apply pole_consumer FanAllMiddleNative.Pole.initial c0
  · rw [FanAllMiddleNative.Pole.initial_boundary]
    decide
  · rw [FanAllMiddleNative.Pole.initial_boundary]
    decide
  · rw [FanAllMiddleNative.Pole.initial_boundary]
    decide
  · intro i
    fin_cases i <;> rw [FanAllMiddleNative.Pole.initial_boundary] <;> decide
  · intro i
    fin_cases i <;> rw [FanAllMiddleNative.Pole.initial_boundary] <;> decide

end FourColor.FanSevenSourceNative
