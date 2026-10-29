import MettapediaFourColor.FanSevenHatIndependence
import MettapediaFourColor.EvenWheelAttachmentReading
import MettapediaFourColor.RotationStarArc

/-!
# Exact native ports of a degree-seven four-pentagon fan

The first three hub neighbours and five consecutive actual wheel hats
form the eight ports. Wheel boundary separation makes them distinct and
keeps them outside the five-vertex fan core. Only four rim vertices are
prescribed degree five; every other rim vertex merely has degree at least
five. Those four complete stars supply the successive hat edges.
-/

namespace FourColor.FanSevenNativePorts

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (data : Data G) (d : G.Dart) (cyclic : data.IsVertexwiseCyclic)
  (degree : G.degree d.fst = 7) (tri : Triangular data)

abbrev petal := EvenWheelBoundaryReading.petal data d (n := 2)
def inner (i : Fin 4) : Index 2 := i.natAdd 3

variable (room : ∀ i : Index 2, 5 ≤ G.degree (petal data d i))

abbrev hat := WheelHatReading.hat data d cyclic degree tri room
abbrev point := EvenWheelAttachmentReading.point data d cyclic degree tri

def portValue : Fin 8 → V :=
  ![petal data d 0,petal data d 1,petal data d 2,
    hat data d cyclic degree tri room 2,hat data d cyclic degree tri room 3,
    hat data d cyclic degree tri room 4,hat data d cyclic degree tri room 5,
    hat data d cyclic degree tri room 6]

def exteriorSet : Set V := {v | v ≠ d.fst ∧ ∀ i : Fin 4, v ≠ petal data d (inner i)}
abbrev Exterior := exteriorSet data d
def exterior : SimpleGraph (Exterior data d) := G.induce (exteriorSet data d)

variable (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
  Corner data a b c ∨ Corner data a c b)
  (chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
    a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e)

theorem port_ne_hub (i : Fin 8) : portValue data d cyclic degree tri room i ≠ d.fst := by
  fin_cases i
  all_goals first
    | exact (EvenWheelBoundaryReading.petal_adjacent data d _).ne.symm
    | exact WheelHatReading.hat_ne_hub data d cyclic degree tri room _

include facial in
theorem port_ne_inner (i : Fin 8) (j : Fin 4) :
    portValue data d cyclic degree tri room i ≠ petal data d (inner j) := by
  fin_cases i
  all_goals first
    | exact (EvenWheelBoundaryReading.petal_injective data d cyclic degree).ne
        (by intro eq; have h := congrArg Fin.val eq; simp [inner] at h; omega)
    | exact WheelHatReading.hat_ne_petal data d cyclic degree tri room facial _ _

def port (i : Fin 8) : Exterior data d :=
  ⟨portValue data d cyclic degree tri room i,
    port_ne_hub data d cyclic degree tri room i,
    port_ne_inner data d cyclic degree tri room facial i⟩

section
include facial chord
set_option maxHeartbeats 1600000 in
-- Expand the 64 symbolic port pairs using the shared separation laws.
theorem port_injective : Function.Injective (port data d cyclic degree tri room facial) := by
  have pinj := EvenWheelBoundaryReading.petal_injective data d cyclic degree
  have hinj := WheelHatReading.hat_injective data d cyclic degree tri room facial chord
  have apart := WheelHatReading.hat_ne_petal data d cyclic degree tri room facial
  intro i j same
  have eq := congrArg Subtype.val same
  change portValue data d cyclic degree tri room i =
    portValue data d cyclic degree tri room j at eq
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact False.elim (pinj.ne (by decide +kernel) eq)
    | exact False.elim (apart _ _ eq)
    | exact False.elim (apart _ _ eq.symm)
    | exact False.elim (hinj.ne (by decide +kernel) eq)

end

theorem point_before (i : Index 2) :
    hat data d cyclic degree tri room (i-1) = point data d cyclic degree tri i 3 := by
  simp only [hat,WheelHatReading.hat,WheelHatReading.port,
    EvenWheelBoundaryReading.boundary,sub_add_cancel,point,
    EvenWheelAttachmentReading.point,WheelNeighborhood.neighbor]

theorem point_after (i : Index 2) :
    point data d cyclic degree tri i (G.degree (petal data d i)-1) =
      hat data d cyclic degree tri room i :=
  EvenWheelBoundaryReading.last_seam data d cyclic degree tri i

theorem hat_step (i : Index 2) (five : G.degree (petal data d i) = 5) :
    G.Adj (hat data d cyclic degree tri room (i-1))
      (hat data d cyclic degree tri room i) := by
  have step := RotationStarArc.consecutive data tri
    (EvenWheelBoundaryReading.base data d cyclic degree tri i) 3
  change G.Adj (point data d cyclic degree tri i 3) (point data d cyclic degree tri i 4) at step
  rw [← point_before data d cyclic degree tri room] at step
  have last := point_after data d cyclic degree tri room i
  rw [five] at last
  exact last ▸ step

def fiveRow (i : Index 2) : Fin 5 → V :=
  ![petal data d (i+1),d.fst,petal data d (i-1),
    hat data d cyclic degree tri room (i-1),hat data d cyclic degree tri room i]

/-- All five positions are read from the same complete actual star. -/
theorem fiveRow_reading (i : Index 2) (five : G.degree (petal data d i) = 5) (j : Fin 5) :
    point data d cyclic degree tri i j.val = fiveRow data d cyclic degree tri room i j := by
  fin_cases j
  · rfl
  · exact EvenWheelBoundaryReading.around_one data d cyclic degree tri i
  · exact EvenWheelBoundaryReading.around_two data d cyclic degree tri i
  · exact (point_before data d cyclic degree tri room i).symm
  · change point data d cyclic degree tri i 4 = hat data d cyclic degree tri room i
    simpa only [five] using point_after data d cyclic degree tri room i

/-- This is complete adjacency, including every possible ambient vertex. -/
theorem five_neighbors (i : Index 2) (five : G.degree (petal data d i) = 5) (v : V) :
    G.Adj (petal data d i) v ↔ ∃ j : Fin 5, fiveRow data d cyclic degree tri room i j = v := by
  constructor
  · intro edge
    obtain ⟨p,bound,same⟩ := FacialStarCompletion.covers data cyclic
      (EvenWheelBoundaryReading.base data d cyclic degree tri i)
      (⟨(petal data d i,v),edge⟩ : G.Dart) rfl
    change p < G.degree (petal data d i) at bound
    rw [five] at bound
    refine ⟨⟨p,bound⟩,?_⟩
    exact (fiveRow_reading data d cyclic degree tri room i five ⟨p,bound⟩).symm.trans
      (congrArg (fun d : G.Dart => d.snd) same)
  · rintro ⟨j,rfl⟩
    rw [← fiveRow_reading data d cyclic degree tri room i five j]
    exact EvenWheelAttachmentReading.point_adj data d cyclic degree tri i j.val

include facial in
theorem edges (five : ∀ i : Fin 4, G.degree (petal data d (inner i)) = 5) (i : Fin 8) :
    (exterior data d).Adj (port data d cyclic degree tri room facial i)
      (port data d cyclic degree tri room facial (i+1)) := by
  fin_cases i
  · exact (Corner.rotate data tri
      (EvenWheelBoundaryReading.hub_corner data d cyclic degree 0)).1
  · exact (Corner.rotate data tri
      (EvenWheelBoundaryReading.hub_corner data d cyclic degree 1)).1
  · exact WheelHatReading.left_adj data d cyclic degree tri room 2
  · exact hat_step data d cyclic degree tri room 3 (five 0)
  · exact hat_step data d cyclic degree tri room 4 (five 1)
  · exact hat_step data d cyclic degree tri room 5 (five 2)
  · exact hat_step data d cyclic degree tri room 6 (five 3)
  · exact (WheelHatReading.right_adj data d cyclic degree tri room 6).symm

end
end FourColor.FanSevenNativePorts
