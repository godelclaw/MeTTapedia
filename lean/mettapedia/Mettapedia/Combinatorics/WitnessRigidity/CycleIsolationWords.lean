import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationNine

/-!
# Independent path choices inside each of nine triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

noncomputable def fill (u v w : V) (i : Fin 9) (y : V → Colour) (j : V) :=
  if j = u then (frame i).1 else if j = v then (frame i).2.1 else
    if j = w then (frame i).2.2 else y j

variable (nd : (u::v::(p++[w])).Nodup)

include nd

theorem ends (i : Fin 9) (y : V → Colour) :
    (fill u v w i y u,fill u v w i y v,fill u v w i y w) = frame i := by
  obtain ⟨hu,rest⟩ := List.nodup_cons.mp nd
  obtain ⟨hv,_⟩ := List.nodup_cons.mp rest
  simp at hu hv
  simp [fill,Ne.symm hu.1,Ne.symm hu.2.2,Ne.symm hv.2]

theorem interior (i : Fin 9) (y : V → Colour) (j : V) (hj : j ∈ p) :
    fill u v w i y j = y j := by
  obtain ⟨hu,rest⟩ := List.nodup_cons.mp nd
  obtain ⟨hv,tail⟩ := List.nodup_cons.mp rest
  have ju : j ≠ u := fun e => hu (by simp [← e,hj])
  have jv : j ≠ v := fun e => hv (by simp [← e,hj])
  have jw : j ≠ w := fun e => (ListObstruction.nodup_join.mp tail).2.2 hj (by simp [e])
  simp [fill,ju,jv,jw]

theorem fill_ok (i : Fin 9) (y : V → Colour)
    (chain : ((frame i).2.1::(p.map y++[(frame i).2.2])).IsChain (· ≠ ·)) :
    Eligible u v p w (fill u v w i y) := by
  have map : p.map (fill u v w i y) = p.map y :=
    List.map_congr_left (interior nd i y)
  have e := ends nd i y
  rw [Prod.ext_iff,Prod.ext_iff] at e
  dsimp only at e
  constructor
  · rw [e.1,e.2.1,e.2.2]
    exact frame_ok i
  apply (List.isChain_map (R := (· ≠ ·)) _).mp
  rw [List.map_append,List.map_cons,List.map_singleton,map,e.2.1,e.2.2,List.cons_append]
  exact chain

theorem read_back {i j : Fin 9} (same :
    Same (fill u v w i y) (fill u v w j z) (u::v::(p++[w])).toFinset) :
    i = j ∧ Same y z p.toFinset := by
  constructor
  · apply frame_inj
    rw [← ends nd i y,← ends nd j z,same u (by simp),same v (by simp),same w (by simp)]
  intro k hk
  have mem := List.mem_toFinset.mp hk
  rw [← interior nd i y k mem,← interior nd j z k mem]
  exact same k (by simp [mem])

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
