import MettapediaFourColor.JunctionStripPatterns

/-!
# A pentagonal cone with an arbitrary-length strip end

Five literal triangular sectors meet at a degree-five apex. Either of the
two existing transposition strip states extends across the apex. Away from
the slit the field is the ordinary three-colouring; next to the slit it is
the same periodic strip field, all the way to the apex. No new field table
or search is used when the radius is increased.

The sectors and their common rays are identified explicitly. This theorem
does not supply an injective conical chart in an arbitrary spherical map.
-/
namespace FourColor.PentagonalConeColouring
open TriangularColourFlux PeriodicTriangularStrip

abbrev Sector := Fin 5
abbrev Small := Fin 7

def state (mode : Bool) : JunctionStripPatterns.State := if mode then 2 else 1

def palette : Colour → Colour := ![0,2,1,3]

/-- Retain the first four coordinates and a complete period thereafter. -/
def index (n : ℕ) : Small :=
  ⟨if n < 4 then n else 4+(n-4)%3,by split <;> omega⟩

def next (i : Small) : Small :=
  ⟨if i.val=6 then 4 else i.val+1,by split <;> omega⟩

theorem index_succ (n : ℕ) : index (n+1) = next (index n) := by
  apply Fin.ext
  simp only [index,next]
  split_ifs <;> omega

theorem index_zero : index 0 = 0 := rfl

theorem index_mod (n : ℕ) : (index n).val % 3 = n % 3 := by
  simp only [index]
  split_ifs <;> omega

def pattern (mode : Bool) (k : Sector) (i j : Small) : Colour :=
  if i=0 ∧ j=0 then palette (JunctionStripPatterns.colour (state mode) 0 3)
  else if h : k=0 ∧ j.val≤3 then
    palette (JunctionStripPatterns.colour (state mode)
      (PeriodicTriangularStrip.index i.val) ⟨j.val+3,by omega⟩)
  else if k=4 ∧ i.val≤3 then
    palette (JunctionStripPatterns.colour (state mode)
      (PeriodicTriangularStrip.index (i.val+j.val)) ⟨3-i.val,by omega⟩)
  else ⟨((if k.val%2=0 then i.val+2*j.val else 2*i.val+j.val)%3),by omega⟩

def field (mode : Bool) (k : Sector) (i j : ℕ) : Colour :=
  pattern mode k (index i) (index j)

private theorem horizontal_checked : ∀ (mode : Bool) (k : Sector) (i j : Small),
    pattern mode k i j ≠ pattern mode k (next i) j := by decide +kernel

private theorem vertical_checked : ∀ (mode : Bool) (k : Sector) (i j : Small),
    pattern mode k i j ≠ pattern mode k i (next j) := by decide +kernel

private theorem diagonal_checked : ∀ (mode : Bool) (k : Sector) (i j : Small),
    pattern mode k (next i) j ≠ pattern mode k i (next j) := by decide +kernel

private theorem rays_checked : ∀ (mode : Bool) (k : Sector) (n : Small),
    pattern mode k 0 n = pattern mode (k+1) n 0 := by decide +kernel

private theorem apex_checked : ∀ (mode : Bool) (k : Sector),
    pattern mode k 0 0 = pattern mode 0 0 0 := by decide +kernel

theorem horizontal (mode : Bool) (k : Sector) (i j : ℕ) :
    field mode k i j ≠ field mode k (i+1) j := by
  simpa only [field,index_succ] using horizontal_checked mode k (index i) (index j)

theorem vertical (mode : Bool) (k : Sector) (i j : ℕ) :
    field mode k i j ≠ field mode k i (j+1) := by
  simpa only [field,index_succ] using vertical_checked mode k (index i) (index j)

theorem diagonal (mode : Bool) (k : Sector) (i j : ℕ) :
    field mode k (i+1) j ≠ field mode k i (j+1) := by
  simpa only [field,index_succ] using diagonal_checked mode k (index i) (index j)

theorem rays (mode : Bool) (k : Sector) (n : ℕ) :
    field mode k 0 n = field mode (k+1) n 0 := rays_checked mode k (index n)

theorem apex (mode : Bool) (k : Sector) :
    field mode k 0 0 = field mode 0 0 0 := apex_checked mode k

/-- Canonical vertices retain each common ray only once. The natural
coordinate in the first component is one less than its positive radius. -/
abbrev Vertex := Option (Sector × ℕ × ℕ)

def site (k : Sector) (i j : ℕ) : Vertex :=
  if i=0 then if j=0 then none else some (k+1,j-1,0)
  else some (k,i-1,j)

def value (mode : Bool) : Vertex → Colour
  | none => field mode 0 0 0
  | some (k,i,j) => field mode k (i+1) j

theorem site_value (mode : Bool) (k : Sector) (i j : ℕ) :
    value mode (site k i j) = field mode k i j := by
  by_cases iz : i=0
  · subst i
    by_cases jz : j=0
    · subst j
      exact (apex mode k).symm
    · simp only [site,ite_true,jz,ite_false,value]
      rw [show j-1+1=j by omega]
      exact (rays mode k j).symm
  · simp only [site,iz,ite_false,value]
    rw [show i-1+1=i by omega]

inductive Arc : Vertex → Vertex → Prop
  | horizontal (k : Sector) (i j : ℕ) : Arc (site k i j) (site k (i+1) j)
  | vertical (k : Sector) (i j : ℕ) : Arc (site k i j) (site k i (j+1))
  | diagonal (k : Sector) (i j : ℕ) : Arc (site k (i+1) j) (site k i (j+1))

theorem arc_distinct (mode : Bool) {v w : Vertex} (edge : Arc v w) :
    value mode v ≠ value mode w := by
  cases edge with
  | horizontal k i j => simpa only [site_value] using horizontal mode k i j
  | vertical k i j => simpa only [site_value] using vertical mode k i j
  | diagonal k i j => simpa only [site_value] using diagonal mode k i j

def graph : SimpleGraph Vertex where
  Adj v w := Arc v w ∨ Arc w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h <;> exact arc_distinct false h rfl⟩

/-- The common field colours the whole infinite cone. Restriction gives
every radius without selecting new cap witnesses. -/
def colouring (mode : Bool) : graph.Coloring Colour := .mk (value mode) (by
  intro v w edge
  rcases edge with edge | edge
  · exact arc_distinct mode edge
  · exact (arc_distinct mode edge).symm)

end FourColor.PentagonalConeColouring
