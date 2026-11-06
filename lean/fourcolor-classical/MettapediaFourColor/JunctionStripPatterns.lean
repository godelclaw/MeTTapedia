import MettapediaFourColor.PeriodicTriangularStrip

/-!
# Thirteen compatible periodic strip states

Each state is a complete three-column colouring of a five-row interior
strip. The two boundary rails use three colours; the entries retain the
joint information needed at a junction. The seam and all actual diagonal
edges are checked before the pattern is repeated to arbitrary length.
-/
namespace FourColor.JunctionStripPatterns
open TriangularColourFlux

abbrev State := Fin 13
abbrev Phase := Fin 6

def permutation : Phase → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

def phase : State → Phase := ![0,1,1,2,2,3,3,3,4,4,4,5,5]

def bytes (state : ℕ) : ByteArray :=
  (match state with
    | 0 => "020121013203212132032"
    | 1 => "021012010230122102301"
    | 2 => "020312013203122131031"
    | 3 => "020120113201202132012"
    | 4 => "021030110321302103212"
    | 5 => "020123113201022132310"
    | 6 => "020302113213022132130"
    | 7 => "021032110210322103210"
    | 8 => "021013210230102102321"
    | 9 => "020120213203102132031"
    | 10 => "021030210212302103121"
    | 11 => "023013210132012301320"
    | 12 => "020301213213012132120"
    | _ => "").toUTF8

def colour (s : State) (x : Fin 3) (y : Fin 7) : Colour :=
  ⟨(((bytes s.val).data.getD (7*x.val+y.val) 0).toNat-48)%4,
    Nat.mod_lt _ (by decide)⟩

theorem valid : ∀ s : State, PeriodicTriangularStrip.Valid (colour s) := by
  unfold PeriodicTriangularStrip.Valid
  decide +kernel

theorem rails : ∀ (s : State) (x : Fin 3),
    colour s x 0 = x.castSucc ∧
    colour s x 6 = (permutation (phase s) x).castSucc := by decide +kernel

def strip (s : State) (length : ℕ) : TriangularStripFlux.Colouring length 6 :=
  PeriodicTriangularStrip.colouring (colour s) (valid s) length

end FourColor.JunctionStripPatterns
