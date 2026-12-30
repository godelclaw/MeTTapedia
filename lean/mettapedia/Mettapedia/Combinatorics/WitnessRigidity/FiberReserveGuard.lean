import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorIntersection

/-!
# Checking whether a partial assignment still admits an input satisfying a promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

/-- The order and the promise are unrestricted. A guard may reject a completable
prefix. Every prefix it allows must admit a completion. -/
structure Guard (I B : Type) (f : Test I) where
  start : Option B
  put : B → I → Bool → Option B
  mark : Finset I → Bits I → Option B
  empty : ∀ x, mark ∅ x = start
  update : ∀ {U x a i}, mark U x = some a → i ∉ U →
    mark (U ∪ {i}) x = put a i (x i)
  extend : ∀ {U x}, mark U x ≠ none → ∃ y, f y ∧ ∀ i ∈ U, y i = x i

/-- All runs on the promise are read-once, including rejecting runs. -/
def On (M : Machine I Q) (f : Test I) :=
  ∀ x, f x → ∀ t i, M.query (atState M x t) = some i → i ∉ seen M x t

variable (C : Guard I B f) (M : Machine I Q)

def encode (q : Q) (a : Option B) : Option (Q × B) := a.map fun b => (q,b)

def guarded : Machine I (Option (Q × B)) where
  start := encode M.start C.start
  query
    | none => none
    | some (q,_) => M.query q
  next
    | none, _ => none
    | some (q,a), d => (M.query q).bind fun i => encode (M.next q d) (C.put a i d)
  final
    | none => False
    | some (q,_) => M.final q

def Allows (x : Bits I) (t : ℕ) :=
  ∀ k ≤ t, C.mark (seen M x k) x ≠ none

def marked (x : Bits I) (t : ℕ) :=
  encode (atState M x t) (C.mark (seen M x t) x)

theorem fresh (hf : On M f) (h : C.mark (seen M x t) x ≠ none)
    (hi : M.query (atState M x t) = some i) : i ∉ seen M x t := by
  obtain ⟨y,hy,he⟩ := C.extend h
  obtain ⟨hr,hs⟩ := trace_eq (M := M) (s := M.start) (t := t) (x := x) (y := y) he
  change atState M y t = atState M x t at hs
  rw [← hs] at hi
  rw [seen,← hr]
  exact hf y hy t i hi
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
