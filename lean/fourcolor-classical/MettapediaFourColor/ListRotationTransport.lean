import Mathlib.GroupTheory.Perm.List

/-! # Cyclic-list rotation commutes with injective vertex transport -/

namespace FourColor.ListRotationTransport

theorem next_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (injective : Function.Injective f) (xs : List V)
    (distinct : xs.Nodup) (x : V) (member : x ∈ xs) :
    (xs.map f).formPerm (f x) = f (xs.formPerm x) := by
  obtain ⟨i,bound,rfl⟩ := List.getElem_of_mem member
  rw [List.formPerm_apply_getElem xs distinct i bound]
  have mapped := List.formPerm_apply_getElem (xs.map f) (List.Nodup.map injective distinct) i
    (by simpa only [List.length_map] using bound)
  simpa only [List.getElem_map,List.length_map] using mapped

end FourColor.ListRotationTransport
