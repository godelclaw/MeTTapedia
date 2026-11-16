import MettapediaFourColor.FivePortCycleTangle

/-! # The sorted five-port coordinates enumerate their actual roles

The two lists partition the ten actual vertices. Every indexed position
has its declared role, and every vertex of that role occurs exactly once.
-/
namespace FourColor.FivePortPositions

open FivePortLayerWitness (position positions)

theorem selected (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (side : Bool) (i : Fin 5) : mask.val.testBit (position mask.val side i).val = side := by
  have length := FivePortLayerWitness.position_lengths mask five side
  have bound : i.val < (positions mask.val side).length := by omega
  have member : (positions mask.val side)[i.val]! ∈ positions mask.val side := by
    rw [getElem!_pos (positions mask.val side) i.val bound]
    exact List.getElem_mem bound
  have actual := (List.mem_filter.mp member).2
  change mask.val.testBit ((positions mask.val side)[i.val]! % 10) = side
  rw [Nat.mod_eq_of_lt (FivePortLayerWitness.position_bound mask five side i)]
  simpa only [beq_iff_eq] using actual

theorem injective (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (side : Bool) : Function.Injective (position mask.val side) := by
  have entire := (FivePortCycleTangle.placement_bijective mask five).1
  intro i j same
  cases side with
  | false => exact Sum.inr.inj (entire same)
  | true => exact Sum.inl.inj (entire same)

theorem covers (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (side : Bool) (j : Fin 10) (role : mask.val.testBit j.val = side) :
    ∃ i : Fin 5, position mask.val side i = j := by
  obtain ⟨p,atVertex⟩ := (FivePortCycleTangle.placement_bijective mask five).2 j
  cases p with
  | inl i =>
    change position mask.val true i = j at atVertex
    have actual := selected mask five true i
    rw [atVertex,role] at actual
    cases side with
    | false => cases actual
    | true => exact ⟨i,atVertex⟩
  | inr i =>
    change position mask.val false i = j at atVertex
    have actual := selected mask five false i
    rw [atVertex,role] at actual
    cases side with
    | false => exact ⟨i,atVertex⟩
    | true => cases actual

end FourColor.FivePortPositions
