import MettapediaFourColor.BoundaryEarRepair
import MettapediaFourColor.BoundaryFanRepair

/-!
# A boundary split and fan do not transport the capped triangle strip

The first graph is the fourteen-vertex free completion of the five-vertex
path-square core. Add an ear at its boundary edge 4--5, then a three-neighbour
fan at the new ear and old vertices 5,6. The resulting proper colouring has
no compatible colouring of the next path-square strip. Its last two core
vertices would be adjacent and forced to the same colour.

This refutes the specified pointwise boundary-reconstruction implication.
It does not refute Kempe repair of either strip or a different transfer law.
The correspondence with classical configurations 7 and 13, including cyclic
orders, is independently checked by the companion program. The reference
configuration mathematics is due to Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port.
-/

namespace FourColor.TriangleStripTransportObstruction

open Color KempeBoundarySplit

private def fromEdges (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun v w => (v.val,w.val) ∈ edges)

private instance (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (fromEdges n edges).Adj := by
  unfold fromEdges
  infer_instance

def parent : SimpleGraph (Fin 14) := fromEdges 14 [(0,1), (0,8), (0,9), (0,11), (1,2), (1,9), (2,3), (2,9), (2,10), (3,4), (3,10), (3,13), (4,5), (4,13), (5,6), (5,12), (5,13), (6,7), (6,12), (7,8), (7,11), (7,12), (8,11), (9,10), (9,11), (10,11), (10,12), (10,13), (11,12), (12,13)]

def target : SimpleGraph (Fin 16) := fromEdges 16 [(0,1), (0,9), (0,10), (0,12), (1,2), (1,10), (2,3), (2,10), (2,11), (3,4), (3,11), (3,14), (4,5), (4,14), (5,6), (5,14), (5,15), (6,7), (6,15), (7,8), (7,13), (7,15), (8,9), (8,12), (8,13), (9,12), (10,11), (10,12), (11,12), (11,13), (11,14), (12,13), (13,14), (13,15), (14,15)]

instance : DecidableRel parent.Adj := by unfold parent; infer_instance
instance : DecidableRel target.Adj := by unfold target; infer_instance

def parentValues : Fin 14 → Color :=
  ![c0,c1,c0,c1,c0,c2,c1,c2,c3,c3,c2,c1,c0,c3]

def parentColour : parent.Coloring Color :=
  .mk parentValues (by decide +kernel)

abbrev earGraph := BoundaryEarRepair.ear parent 4 5

def earColour : earGraph.Coloring Color :=
  BoundaryEarRepair.extend parentColour c3 (by decide +kernel) (by decide +kernel)

abbrev constructed := BoundaryFanRepair.grow earGraph none (some 5) (some 6)

def constructedColour : constructed.Coloring Color :=
  BoundaryFanRepair.extend earColour c0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def constructedPorts : List (Option (Option (Fin 14))) :=
  [some (some 0),some (some 1),some (some 2),some (some 3),some (some 4),
   some none,none,some (some 6),some (some 7),some (some 8)]

def targetPorts : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9]

def word : List Color := [c1,c1,c1,c1,c3,c3,c1,c3,c1,c3]

/-- A genuine colouring supplies the full joint output trace. -/
theorem constructed_trace : GraphTrace constructed constructedPorts word :=
  ⟨constructedColour,by decide +kernel⟩

private theorem untrace_word : ∀ a : Color,
    untrace a word = [a+c0,a+c1,a+c0,a+c1,a+c0,a+c3,a+c0,a+c1,a+c2,a+c3] := by
  decide +kernel

private theorem same_missing : ∀ a x y : Color,
    x ≠ a+c0 → x ≠ a+c1 → x ≠ a+c3 →
    y ≠ a+c0 → y ≠ a+c1 → y ≠ a+c3 → x = y := by
  decide +kernel

/-- Failure is at the joint trace, so a common palette shift cannot help. -/
theorem target_trace_impossible : ¬ GraphTrace target targetPorts word := by
  rintro ⟨k,hk⟩
  have ring : [k 0,k 1,k 2,k 3,k 4,k 5,k 6,k 7,k 8,k 9] =
      [k 0+c0,k 0+c1,k 0+c0,k 0+c1,k 0+c0,k 0+c3,k 0+c0,k 0+c1,k 0+c2,k 0+c3] := by
    calc
      _ = untrace (k 0) (trace [k 0,k 1,k 2,k 3,k 4,k 5,k 6,k 7,k 8,k 9]) :=
        (untrace_trace (k 0) _).symm
      _ = untrace (k 0) word := by
        rw [hk]
        rfl
      _ = _ := untrace_word _
  have h3 : k 3 = k 0+c1 := by
    simpa using congrArg (fun xs : List Color => xs.getD 3 c0) ring
  have h4 : k 4 = k 0+c0 := by
    simpa using congrArg (fun xs : List Color => xs.getD 4 c0) ring
  have h5 : k 5 = k 0+c3 := by
    simpa using congrArg (fun xs : List Color => xs.getD 5 c0) ring
  have h6 : k 6 = k 0+c0 := by
    simpa using congrArg (fun xs : List Color => xs.getD 6 c0) ring
  have h7 : k 7 = k 0+c1 := by
    simpa using congrArg (fun xs : List Color => xs.getD 7 c0) ring
  have different (u v : Fin 16) (h : target.Adj u v) : k u ≠ k v := k.valid h
  have a0 : k 14 ≠ k 0+c0 := by
    simpa only [h4] using different 14 4 (by decide +kernel)
  have a1 : k 14 ≠ k 0+c1 := by
    simpa only [h3] using different 14 3 (by decide +kernel)
  have a3 : k 14 ≠ k 0+c3 := by
    simpa only [h5] using different 14 5 (by decide +kernel)
  have b0 : k 15 ≠ k 0+c0 := by
    simpa only [h6] using different 15 6 (by decide +kernel)
  have b1 : k 15 ≠ k 0+c1 := by
    simpa only [h7] using different 15 7 (by decide +kernel)
  have b3 : k 15 ≠ k 0+c3 := by
    simpa only [h5] using different 15 5 (by decide +kernel)
  exact different 14 15 (by decide +kernel)
    (same_missing (k 0) (k 14) (k 15) a0 a1 a3 b0 b1 b3)

/-- The available split/fan law is not a reconstruction into the next strip. -/
theorem transfer_refuted :
    ¬ ∀ et, GraphTrace constructed constructedPorts et → GraphTrace target targetPorts et :=
  fun h => target_trace_impossible (h word constructed_trace)

/-- The target has a complete colouring after changing the boundary.
The obstruction is to transport of the specified trace, not colourability. -/
def repairedColour : target.Coloring Color :=
  .mk (![c0,c1,c0,c2,c0,c3,c0,c1,c2,c3,c2,c3,c1,c0,c1,c2]) (by decide +kernel)

theorem target_colourable : Nonempty (target.Coloring Color) := ⟨repairedColour⟩

theorem repaired_boundary : targetPorts.map repairedColour =
    [c0,c1,c0,c2,c0,c3,c0,c1,c2,c3] := by decide +kernel

end FourColor.TriangleStripTransportObstruction
