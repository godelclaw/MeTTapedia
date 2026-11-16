import MettapediaFourColor.NativeReversedFiveInterface
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Ordered coordinates on an actual simple shore circuit

Coordinates enumerate the original walk, including its closing edge.
Injectivity and edge completeness come from the actual cycle witness.
No graph colouring or successful decomposition is supplied as input.
-/
namespace FourColor.NativeCycleCoordinates

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {root : V}
  (walk : G.Walk root root) {n : ℕ} [NeZero n] (length : walk.length = n)

def vertex (_length : walk.length = n) (i : Fin n) : V := walk.getVert i.val

omit [NeZero n] in
theorem injective (cycle : walk.IsCycle) : Function.Injective (vertex walk length) := by
  intro i j same
  apply Fin.ext
  exact cycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) same

omit [NeZero n] in
theorem on_support (i : Fin n) : vertex walk length i ∈ walk.support :=
  walk.getVert_mem_support i.val

theorem covers (v : V) (member : v ∈ walk.support) :
    ∃ i : Fin n, vertex walk length i = v := by
  obtain ⟨i,same,bound⟩ := Walk.mem_support_iff_exists_getVert.mp member
  by_cases last : i = n
  · refine ⟨0,?_⟩
    have first : vertex walk length 0 = root := walk.getVert_zero
    have endAt : walk.getVert i = root := by rw [last,← length,Walk.getVert_length]
    exact first.trans (endAt.symm.trans same)
  · exact ⟨⟨i,by omega⟩,same⟩

def coordinates (cycle : walk.IsCycle) : Fin n ≃ {v // v ∈ walk.support} :=
  Equiv.ofBijective (fun i => ⟨vertex walk length i,on_support walk length i⟩)
    ⟨fun _ _ same => injective walk length cycle (congrArg Subtype.val same),by
      intro v
      obtain ⟨i,same⟩ := covers walk length v.val v.property
      exact ⟨i,Subtype.ext same⟩⟩

theorem after (i : Fin n) : vertex walk length (i+1) = walk.getVert (i.val+1) := by
  by_cases before : i.val+1 < n
  · simp only [vertex,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt before]
  · have last : i.val+1 = n := by omega
    have wrap : i+1 = 0 := by apply Fin.ext; simp [Fin.val_add,last]
    rw [wrap,last]
    change walk.getVert 0 = walk.getVert n
    rw [← length,Walk.getVert_length]
    exact walk.getVert_zero

def dart (i : Fin n) : G.Dart := walk.darts[i.val]'(by simp [length])

omit [NeZero n] in
theorem dart_fst (i : Fin n) : (dart walk length i).fst = vertex walk length i :=
  by simp only [dart,Walk.fst_darts_getElem,List.getElem_dropLast,
    Walk.support_getElem_eq_getVert,vertex]

theorem dart_snd (i : Fin n) : (dart walk length i).snd = vertex walk length (i+1) := by
  rw [after]
  simp only [dart,Walk.snd_darts_getElem,List.getElem_tail,Walk.support_getElem_eq_getVert]

theorem adjacent (i : Fin n) : G.Adj (vertex walk length i) (vertex walk length (i+1)) := by
  rw [← dart_fst,← dart_snd]
  exact (dart walk length i).adj

theorem edge_of_member (edge : Sym2 V) (member : edge ∈ walk.edges) :
    ∃ i : Fin n, edge = s(vertex walk length i,vertex walk length (i+1)) := by
  change edge ∈ walk.darts.map SimpleGraph.Dart.edge at member
  obtain ⟨d,onWalk,same⟩ := List.mem_map.mp member
  obtain ⟨i,bound,actual⟩ := List.mem_iff_getElem.mp onWalk
  let index : Fin n := ⟨i,by simpa [length] using bound⟩
  have actualDart : dart walk length index = d := actual
  refine ⟨index,?_⟩
  rw [← same,← actualDart]
  exact congrArg₂ (fun v w => s(v,w)) (dart_fst walk length index)
    (dart_snd walk length index)

theorem neighbour_of_edge (cycle : walk.IsCycle) (i j : Fin n)
    (member : s(vertex walk length i, vertex walk length j) ∈ walk.edges) :
    j = i+1 ∨ j = i-1 := by
  obtain ⟨k,same⟩ := edge_of_member walk length _ member
  rcases Sym2.eq_iff.mp same with forward | backward
  · have first := injective walk length cycle forward.1
    have second := injective walk length cycle forward.2
    exact Or.inl (second.trans (congrArg (·+1) first.symm))
  · have first := injective walk length cycle backward.1
    have second := injective walk length cycle backward.2
    right
    rw [first]
    simpa using second

end
end FourColor.NativeCycleCoordinates
