import MettapediaFourColor.MiddleFrontierWitness
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Constructing the auxiliary fan middle

The graph, original boundary and changing inner frontier are geometric data.
Each actual four-neighbour insertion shortens that frontier by one. A
separate joint observation retains the original boundary predicate on one
complete colouring throughout the construction.
-/

namespace FourColor.FanMiddleConstruction

open Color SimpleGraph MiddleFrontierWitness

/-- Geometric data only: no colourability or noncolourability premise. -/
structure Frontier (r n : ℕ) where
  V : Type
  G : SimpleGraph V
  fintype : Fintype V
  decEq : DecidableEq V
  decAdj : DecidableRel G.Adj
  origin : Fin (r + 3) → V
  hub : V
  middle : List V
  length : middle.length = n + 1
  chain : (hub :: middle ++ [origin 0]).IsChain G.Adj
  rootEdge : G.Adj hub (origin 0)

namespace Frontier

variable {r n : ℕ}

abbrev ports (F : Frontier r n) := F.hub :: F.middle ++ [F.origin 0]
def allowed (F : Frontier r n) (P : List Color → Prop) (k : F.G.Coloring Color) :=
  P (trace (List.ofFn fun i => k (F.origin i)))
def Compatible (F : Frontier r n) (P : List Color → Prop) : Prop :=
  KempeClosed (Observed F.G (F.allowed P) F.ports) ∧ ∃ k, F.allowed P k

def left (F : Frontier r n) := F.middle.headD F.hub
def next (F : Frontier r n) := F.middle.tail.headD F.hub
def remaining (F : Frontier r n) := F.middle.drop 2
def third (F : Frontier r n) := (F.remaining ++ [F.origin 0]).headD (F.origin 0)
def tail (F : Frontier r n) := (F.remaining ++ [F.origin 0]).tail

theorem old_shape (F : Frontier r (n + 1)) :
    F.ports = BoundaryFourFanRepair.oldPorts F.hub F.left F.next F.third F.tail := by
  have h := F.length
  cases hm : F.middle with
  | nil => simp [hm] at h
  | cons x xs => cases xs with
    | nil => simp [hm] at h
    | cons y rest => cases rest <;>
      simp [ports,hm,left,next,third,remaining,tail,BoundaryFourFanRepair.oldPorts]

theorem new_shape (F : Frontier r n) :
    some F.hub :: (none :: F.remaining.map some) ++ [some (F.origin 0)] =
      BoundaryFourFanRepair.newPorts F.hub F.third F.tail := by
  cases h : F.remaining <;>
    simp [third,tail,h,BoundaryFourFanRepair.newPorts,List.map_append]

theorem first_edge (F : Frontier r (n + 1)) : F.G.Adj F.hub F.left := by
  have h : F.ports.IsChain F.G.Adj := F.chain
  rw [F.old_shape] at h
  exact (List.isChain_cons_cons.mp h).1

theorem second_edge (F : Frontier r (n + 1)) : F.G.Adj F.left F.next := by
  have h : F.ports.IsChain F.G.Adj := F.chain
  rw [F.old_shape] at h
  exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).1

theorem third_edge (F : Frontier r (n + 1)) : F.G.Adj F.next F.third := by
  have h : F.ports.IsChain F.G.Adj := F.chain
  rw [F.old_shape] at h
  exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
    (List.isChain_cons_cons.mp h).2).2).1

/-- One real insertion, computed entirely from the geometric frontier. -/
def advance (F : Frontier r (n + 1)) : Frontier r n := by
  letI := F.fintype
  letI := F.decEq
  letI := F.decAdj
  let nextG := BoundaryFourFanRepair.grow F.G F.hub F.left F.next F.third
  have oldTail : (F.third :: F.tail).IsChain F.G.Adj := by
    have h : F.ports.IsChain F.G.Adj := F.chain
    rw [F.old_shape] at h
    exact h.tail.tail.tail
  refine {
    V := Option F.V
    G := nextG
    fintype := inferInstance
    decEq := inferInstance
    decAdj := ?_
    origin := fun i => some (F.origin i)
    hub := some F.hub
    middle := none :: F.remaining.map some
    length := ?_
    chain := ?_
    rootEdge := F.rootEdge }
  · rintro (a | _) (b | _) <;> dsimp only [nextG,BoundaryFourFanRepair.grow] <;>
      infer_instance
  · simp only [List.length_cons,List.length_map,remaining,List.length_drop,F.length]
    omega
  · rw [F.new_shape]
    apply List.isChain_cons_cons.mpr
    refine ⟨Or.inl rfl,?_⟩
    apply List.isChain_cons_cons.mpr
    refine ⟨Or.inr (Or.inr (Or.inr rfl)),?_⟩
    change (List.map some (F.third :: F.tail)).IsChain nextG.Adj
    exact List.isChain_map_of_isChain (f := some) (fun _ _ h => h) oldTail

/-- Each new observation retains the original whole boundary condition. -/
theorem advance_compatible (F : Frontier r (n + 1)) {P : List Color → Prop}
    (cert : F.Compatible P) : F.advance.Compatible P := by
  obtain ⟨closed,live⟩ := cert
  have old := four_closed F.G (F.allowed P) F.hub F.left F.next F.third F.tail
    F.first_edge F.second_edge F.third_edge (by simpa only [← F.old_shape] using closed)
  have exists_field := four_nonempty F.G (F.allowed P) F.hub F.left F.next F.third F.tail
    (by simpa only [← F.old_shape] using closed) live
  constructor
  · change KempeClosed (Observed
      (BoundaryFourFanRepair.grow F.G F.hub F.left F.next F.third)
      (fun k => P (trace (List.ofFn fun i => k (some (F.origin i)))))
      (some F.hub :: (none :: F.remaining.map some) ++ [some (F.origin 0)]))
    rw [F.new_shape]
    simpa only [allowed,four_restrict_apply] using old
  · change ∃ D : (BoundaryFourFanRepair.grow F.G F.hub F.left F.next F.third).Coloring Color,
      P (trace (List.ofFn fun i => D (some (F.origin i))))
    obtain ⟨D,property⟩ := exists_field
    exact ⟨D,by simpa only [allowed,four_restrict_apply] using property⟩

/-- The decreasing index is the actual number of remaining insertions. -/
def finish : (n : ℕ) → Frontier r n → Frontier r 0
  | 0,F => F
  | n + 1,F => finish n F.advance

theorem finish_compatible (P : List Color → Prop) :
    ∀ n, ∀ F : Frontier r n, F.Compatible P → (finish n F).Compatible P := by
  intro n
  induction n with
  | zero => intro F cert; exact cert
  | succ n ih => intro F cert; exact ih F.advance (F.advance_compatible cert)

def petal (F : Frontier r 0) := F.middle.headD F.hub

theorem last_middle (F : Frontier r 0) : F.middle = [F.petal] := by
  have len := F.length
  cases hm : F.middle with
  | nil => simp [hm] at len
  | cons x xs =>
    have tail_nil : xs = [] := by simpa [hm] using len
    simp [petal,hm,tail_nil]

theorem triangle (F : Frontier r 0) :
    F.G.Adj F.hub F.petal ∧ F.G.Adj F.petal (F.origin 0) ∧
      F.G.Adj F.hub (F.origin 0) := by
  have h := F.chain
  rw [F.last_middle] at h
  refine ⟨(List.isChain_cons_cons.mp h).1,?_,F.rootEdge⟩
  exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).1

def capGraph (F : Frontier r 0) := BoundaryFanRepair.grow F.G F.hub F.petal (F.origin 0)
def capOrigin (F : Frontier r 0) (i : Fin (r + 3)) : Option F.V := some (F.origin i)

/-- The last insertion retains one successful original boundary observation. -/
theorem cap_nonempty (F : Frontier r 0) {P : List Color → Prop}
    (cert : F.Compatible P) :
    ∃ D : F.capGraph.Coloring Color, P (trace (List.ofFn fun i => D (F.capOrigin i))) := by
  have h := three_nonempty F.G (F.allowed P) F.hub F.petal (F.origin 0) cert.2
  obtain ⟨D,property⟩ := h
  refine ⟨D,?_⟩
  change F.allowed P (BoundaryFanRepair.restrict D)
  exact property

end Frontier
end FourColor.FanMiddleConstruction
