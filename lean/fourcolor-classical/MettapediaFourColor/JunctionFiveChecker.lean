import MettapediaFourColor.JunctionFiveChecked

/-!
# Joint junction witness checker

Coordinates and adjacency are literal triangular-grid data. The incoming
port is read from the other end of its strip, with all three longitudinal
residues represented. The two outgoing states are chosen jointly.
-/
namespace FourColor.JunctionFive
open TriangularColourFlux JunctionStripPatterns JunctionFiveData
open PackedColourChecker (digit)

abbrev Vertex := Fin 97
abbrev Context := Fin 108
abbrev Port := Fin 3

def point (v : Vertex) : ℤ × ℤ :=
  ((digit 1024 pointWord v.val % 32 : ℤ)-8,
   (digit 1024 pointWord v.val / 32 : ℤ)-8)
def adjacent (v w : Vertex) : Prop :=
  point w - point v ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List (ℤ × ℤ))

instance (v w : Vertex) : Decidable (adjacent v w) := inferInstanceAs (Decidable (_ ∈ _))

def edge (i : Fin 249) : Vertex × Vertex :=
  (⟨(PackedColourChecker.endpoints edgeWord i.val).1%97,Nat.mod_lt _ (by decide)⟩,
   ⟨(PackedColourChecker.endpoints edgeWord i.val).2%97,Nat.mod_lt _ (by decide)⟩)
def sector (v : Vertex) : ℕ := digit 4 sectorWord v.val
/-- The coordinate shift contributes a multiple of three to the hue. -/
def hueIndex (v : Vertex) : Fin 3 :=
  ⟨(digit 1024 pointWord v.val % 32 + 2*(digit 1024 pointWord v.val / 32))%3,
    Nat.mod_lt _ (by decide)⟩

def atPort (i : Port) (j : Fin 7) : Vertex :=
  ⟨digit 128 portWord (7*i.val+j.val)%97,Nat.mod_lt _ (by decide)⟩
def sigma (c : Context) : Fin 3 := ⟨(c.val/36)%3,Nat.mod_lt _ (by decide)⟩
def first (c : Context) : Phase := ⟨(c.val/6)%6,Nat.mod_lt _ (by decide)⟩
def second (c : Context) : Phase := ⟨c.val%6,Nat.mod_lt _ (by decide)⟩
def sectorColour (c : Context) (s : ℕ) (h : Fin 3) : Fin 3 :=
  if s = 0 then h else if s = 1 then permutation (first c) h else permutation (second c) h
def exterior (c : Context) (v : Vertex) : Colour := (sectorColour c (sector v) (hueIndex v)).castSucc
def portPhase (c : Context) (p : Port) : Phase :=
  ⟨digit 8 phaseWord (3*c.val+p.val)%6,Nat.mod_lt _ (by decide)⟩
def start : Phase → ℕ := ![0,1,3,5,8,11]
def row (c : Context) (s : State) : ℕ := (digit 256 offsetWord c.val + s.val - start (portPhase c 0))%234
def output (c : Context) (s : State) (p : Fin 2) : State :=
  ⟨(start (portPhase c p.succ) + digit 4 outputWord (2*row c s+p.val))%13,
    Nat.mod_lt _ (by decide)⟩
def witness (c : Context) (s : State) (v : Vertex) : Colour :=
  ⟨(witnessCode (row c s) / 4^v.val)%4,Nat.mod_lt _ (by decide)⟩

def lowerSector (p : Port) : ℕ := sector (atPort p 0)
def upperSector (p : Port) : ℕ := sector (atPort p 6)
def palette (c : Context) (p : Port) (h : Fin 3) : Fin 3 :=
  if p = 0 then sectorColour c (upperSector p) (sigma c - h)
  else sectorColour c (lowerSector p) h
def recolour (c : Context) (p : Port) (a : Colour) : Colour :=
  if h : a.val < 3 then (palette c p ⟨a.val,h⟩).castSucc else 3
def expected (c : Context) (p : Port) (s : State) (j : Fin 7) : Colour :=
  if p = 0 then recolour c p (colour s (sigma c - 2) (6-j))
  else recolour c p (colour s 2 j)

def allFin (n : ℕ) (test : Fin n → Bool) : Bool :=
  (List.finRange n).all test

def required (c : Context) (s : State) (v : Vertex) : ℕ :=
  digit 5 (requiredCode (row c s)) v.val

def checkBoundary (c : Context) (s : State) : Bool :=
  if phase s != portPhase c 0 then true else
    allFin 97 (fun v => !(sector v < 3) || required c s v == (exterior c v).val) &&
    allFin 7 (fun j => required c s (atPort 0 j) == (expected c 0 s j).val) &&
    allFin 2 (fun p => phase (output c s p) == portPhase c p.succ &&
      allFin 7 (fun j => required c s (atPort p.succ j) ==
        (expected c p.succ (output c s p) j).val))

set_option maxRecDepth 4096 in
theorem boundaryChecked : ∀ c : Context, allFin 13 (checkBoundary c) = true := by
  decide +kernel

end FourColor.JunctionFive
