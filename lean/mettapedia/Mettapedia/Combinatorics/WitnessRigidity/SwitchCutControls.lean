import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutProduct

/-!
# Separating examples

A mixed factor can realize an identity matrix at width one. A local
inequality test need not be expressible as a comparison of traces.
A self-loop can hide a state from every cut.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Controls

theorem mixed (K : Type*) [Field K] (n : ℕ) :
    ∃ M : Fin n → Fin n → Matrix Unit Unit K,
      (Matrix.of fun i j => M i j () ()).rank = n := by
  refine ⟨fun i j => Matrix.of fun _ _ => if i = j then 1 else 0, ?_⟩
  have eq : (Matrix.of (fun i j : Fin n => if i = j then (1:K) else 0)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  exact (congrArg Matrix.rank eq).trans (by simp)

theorem no_trace {T : Type*} (τ : (Bool → Fin 3) → T) :
    ¬Separates (fun p => p false ≠ p true) {false} τ := by
  let p : Bool → Fin 3 := fun i => if i then 1 else 0
  let q : Bool → Fin 3 := fun i => if i then 2 else 1
  intro h
  have eq := (h p (by decide) q (by decide)).mp (by decide)
  have impossible := (h q (by decide) p (by decide)).mpr eq.symm
  exact impossible rfl

def loop : Network Unit Unit Unit Bool where
  allowed _ _ := True
  src _ := ()
  dst _ := ()
  send _ _ := false
  read _ _ := false

theorem loop_bound : loop.Within (fun _ => univ) := fun _ _ _ => mem_univ _

theorem loop_not_full : ¬loop.Full (fun _ => univ) := by
  intro h
  obtain ⟨p,_,bad⟩ := h (fun _ => true) (fun _ => mem_univ _)
  exact Bool.false_ne_true (bad ())

theorem loop_invisible (s : Finset Unit) :
    loop.count s = loop.capacity (fun _ => univ) s := by
  have size : loop.capacity (fun _ => univ) s = 1 := by
    simp [Network.capacity,Network.boundary,Network.crosses,loop]
  refine le_antisymm (loop_bound.le s) ?_
  rw [size]
  have ok : loop.valid (fun _ => ()) := ⟨fun _ => trivial,fun _ => rfl⟩
  exact card_pos.mpr ⟨_,mem_traces.mpr ⟨_,ok,rfl⟩⟩

end Controls

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
