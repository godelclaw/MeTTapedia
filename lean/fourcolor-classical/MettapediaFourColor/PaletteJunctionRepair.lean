import MettapediaFourColor.PaletteJunctionGeometry
import MettapediaFourColor.PaletteJunctionControls

/-!
# Exact interfaces for the common palette junction field

Finite controls choose three short palette words with one common endpoint.
The uniform word theorem supplies the complete core colouring. Short strip
adapters then retain all seven actual colours on each selected port.
The two output states belong to the same common field as the input.
-/
namespace FourColor.PaletteJunction
open TriangularColourFlux JunctionStripPatterns
noncomputable section
set_option maxRecDepth 8192

def row (c : Context) (s : State) : PaletteJunctionControls.Row :=
  ⟨JunctionFive.row c s,by unfold JunctionFive.row; exact Nat.mod_lt _ (by decide)⟩

def scripts (c : Context) (s : State) : Fin 3 → Script :=
  PaletteJunctionControls.script (row c s)

def centre (c : Context) (s : State) : Palette :=
  PaletteWordRepair.walk (initial c 0) (scripts c s 0) 3

def allFin (n : ℕ) (test : Fin n → Bool) : Bool := (List.finRange n).all test

theorem allFin_iff (n : ℕ) (test : Fin n → Bool) :
    allFin n test = true ↔ ∀ i, test i = true := by simp [allFin]

private theorem finish_rows : ∀ c : Context,
    allFin 13 (fun s => if phase s = JunctionFive.portPhase c 0 then
      allFin 3 (fun i => allFin 4 (fun a =>
        PaletteWordRepair.walk (initial c i) (scripts c s i) 3 a == centre c s a))
      else true) = true := by decide +kernel

private theorem finish_checked (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) :
    ∀ (i : Fin 3) (a : Colour),
    PaletteWordRepair.walk (initial c i) (scripts c s i) 3 a = centre c s a := by
  have checked := (allFin_iff 13 _).mp (finish_rows c) s
  simpa [admitted,allFin_iff] using checked

theorem finish (c : Context) (s : State) (admitted : phase s = JunctionFive.portPhase c 0)
    (i : Fin 3) : PaletteWordRepair.walk (initial c i) (scripts c s i) 3 = centre c s :=
  Equiv.ext (finish_checked c s admitted i)

def field (c : Context) (s : State) : Vertex → Colour :=
  PaletteWordRepair.value JunctionFive.graph source (initial c) (scripts c s) (centre c s) rank

def coreColouring (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) : JunctionFive.graph.Coloring Colour :=
  colouring c (scripts c s) (centre c s) (finish c s admitted)

theorem core_value (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) (v : Vertex) :
    coreColouring c s admitted v = field c s v := rfl

def states (c : Context) (s : State) : Port → State :=
  ![s,PaletteJunctionControls.output (row c s) 0,PaletteJunctionControls.output (row c s) 1]

def steps (c : Context) (s : State) (p : Port) : ℕ :=
  PaletteJunctionControls.steps (row c s) p

/-- Decode a normalized adapter colour in the actual lower-rail palette. -/
def adapterRecolour (c : Context) (p : Port) (a : Colour) : Colour :=
  if h : a.val<3 then
    (JunctionFive.sectorColour c (JunctionFive.lowerSector p) (2 + (⟨a.val,h⟩ : Hue))).castSucc
  else 3

def adapterValue (c : Context) (s : State) (p : Port) (x y : ℕ) : Colour :=
  let j : Fin 7 := ⟨y%7,Nat.mod_lt _ (by decide)⟩
  if x = 0 then field c s (JunctionFive.atPort p j)
  else if x = steps c s p then JunctionFive.expected c p (states c s p) j
  else adapterRecolour c p (PaletteJunctionControls.middle (row c s) p (x-1) j)

def EdgesChecked (c : Context) (s : State) : Prop := ∀ p : Port,
    (∀ (x : Fin 7) (y : Fin 6), x.val ≤ steps c s p →
      adapterValue c s p x.val y.val ≠ adapterValue c s p x.val (y.val + 1)) ∧
    (∀ (x : Fin 6) (y : Fin 7), x.val < steps c s p →
      adapterValue c s p x.val y.val ≠ adapterValue c s p (x.val + 1) y.val) ∧
    (∀ (x : Fin 6) (y : Fin 6), x.val < steps c s p →
      adapterValue c s p x.val (y.val + 1) ≠ adapterValue c s p (x.val + 1) y.val)

def BoundaryChecked (c : Context) (s : State) : Prop := ∀ p : Port,
    steps c s p ≤ 6 ∧ steps c s p%3 = 0 ∧ phase (states c s p) = JunctionFive.portPhase c p ∧
    (∀ j : Fin 7, adapterValue c s p (steps c s p) j.val =
      JunctionFive.expected c p (states c s p) j) ∧
    (∀ x : Fin 7, x.val ≤ steps c s p →
      adapterValue c s p x.val 0 =
        (JunctionFive.sectorColour c (JunctionFive.lowerSector p)
          (2 + PeriodicTriangularStrip.index x.val)).castSucc ∧
      adapterValue c s p x.val 6 =
        (JunctionFive.sectorColour c (JunctionFive.upperSector p)
          (2 + PeriodicTriangularStrip.index x.val)).castSucc)

def checkEdges (c : Context) (s : State) : Bool := allFin 3 (fun p =>
    allFin 7 (fun x => allFin 6 (fun y => decide (x.val ≤ steps c s p →
      adapterValue c s p x.val y.val ≠ adapterValue c s p x.val (y.val + 1)))) &&
    allFin 6 (fun x => allFin 7 (fun y => decide (x.val < steps c s p →
      adapterValue c s p x.val y.val ≠ adapterValue c s p (x.val + 1) y.val))) &&
    allFin 6 (fun x => allFin 6 (fun y => decide (x.val < steps c s p →
      adapterValue c s p x.val (y.val + 1) ≠ adapterValue c s p (x.val + 1) y.val))))

def checkBoundary (c : Context) (s : State) : Bool := allFin 3 (fun p =>
    decide (steps c s p ≤ 6 ∧ steps c s p%3 = 0 ∧
      phase (states c s p) = JunctionFive.portPhase c p) &&
    allFin 7 (fun j => adapterValue c s p (steps c s p) j.val ==
      JunctionFive.expected c p (states c s p) j) &&
    allFin 7 (fun x => decide (x.val ≤ steps c s p →
      adapterValue c s p x.val 0 =
        (JunctionFive.sectorColour c (JunctionFive.lowerSector p)
          (2 + PeriodicTriangularStrip.index x.val)).castSucc ∧
      adapterValue c s p x.val 6 =
        (JunctionFive.sectorColour c (JunctionFive.upperSector p)
          (2 + PeriodicTriangularStrip.index x.val)).castSucc)))

theorem edges_rows : ∀ c : Context,
    allFin 13 (fun s => if phase s = JunctionFive.portPhase c 0 then checkEdges c s
      else true) = true := by decide +kernel

theorem boundary_rows : ∀ c : Context,
    allFin 13 (fun s => if phase s = JunctionFive.portPhase c 0 then checkBoundary c s
      else true) = true := by decide +kernel

theorem edges_checked (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) : EdgesChecked c s := by
  have checked := (allFin_iff 13 _).mp (edges_rows c) s
  simpa only [admitted,ite_true,checkEdges,EdgesChecked,allFin_iff,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked

theorem boundary_checked (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) : BoundaryChecked c s := by
  have checked := (allFin_iff 13 _).mp (boundary_rows c) s
  simpa only [admitted,ite_true,checkBoundary,BoundaryChecked,allFin_iff,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using checked

def adapter (c : Context) (s : State) (admitted : phase s = JunctionFive.portPhase c 0)
    (p : Port) : TriangularStripFlux.Colouring (steps c s p) 6 where
  value := adapterValue c s p
  vertical := by
    intro x hx y hy
    have bound := (boundary_checked c s admitted p).1
    exact (edges_checked c s admitted p).1 ⟨x,by omega⟩
      ⟨y,hy⟩ hx
  horizontal := by
    intro x hx y hy
    have bound := (boundary_checked c s admitted p).1
    exact (edges_checked c s admitted p).2.1 ⟨x,by omega⟩
      ⟨y,by omega⟩ hx
  diagonal := by
    intro x hx y hy
    have bound := (boundary_checked c s admitted p).1
    exact (edges_checked c s admitted p).2.2 ⟨x,by omega⟩
      ⟨y,hy⟩ hx

theorem adapter_start (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) (p : Port) (j : Fin 7) :
    (adapter c s admitted p).value 0 j.val =
      coreColouring c s admitted (JunctionFive.atPort p j) := by
  simp [adapter,adapterValue,Nat.mod_eq_of_lt j.isLt,core_value]

theorem adapter_end (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) (p : Port) (j : Fin 7) :
    (adapter c s admitted p).value (steps c s p) j.val =
      JunctionFive.expected c p (states c s p) j := (boundary_checked c s admitted p).2.2.2.1 j

end
end FourColor.PaletteJunction
