import Mettapedia.GraphTheory.FourColor.L0SevenPortRestoration

/-! # A finite closing policy for the wired cap

The observation retains every cap colour, the common seam colours and the
outside word. A move is checked on that complete observation. Outside
matchings are quantified universally; no favourable matching is selected.
The decreasing layer here closes this fixed patch. It is not a progress
measure for arbitrary native neighbourhoods.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy

open Color L0WiredCapData L0CanonicalObstruction
open L0WiredCapFinite

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Profile := Fin 36

def byte (data : ByteArray) (i : Nat) : Nat := (data[i]?.getD 0).toNat

def observation (s : Profile) (i : Obs) : Col :=
  ⟨byte profileData (21*s.val+i.val) % 3,Nat.mod_lt _ (by decide)⟩
def height (s : Profile) : Nat := byte profileRankData s.val
def row (s : Profile) : Nat := byte profileRowData s.val
def movePair (s : Profile) : Fin 3 :=
  ⟨byte movePairData (row s) % 3,Nat.mod_lt _ (by decide)⟩
def selection (s : Profile) (j : Fin 5) (i : Obs) : Bool :=
  byte selectionBitData (21*(5*row s+j.val)+i.val) == 1
def target (s : Profile) (j : Fin 5) : Profile :=
  ⟨byte targetData (5*row s+j.val) % 36,Nat.mod_lt _ (by decide)⟩
def gaugeIndex (s : Profile) (j : Fin 5) : Fin 6 :=
  ⟨byte gaugeData (5*row s+j.val) % 6,Nat.mod_lt _ (by decide)⟩

def gauge (g : Fin 6) : Col → Col :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] g

def nativeWord (s : Profile) : FullereneL0ColourContract.Word :=
  fun i => palette (observation s (![7,10,16,17,18,5] i))

def ActiveMate (s : Profile) (m : Fin 7 → Fin 7) : Prop :=
  ∀ p, m p ≠ p ↔ active (movePair s) (observation s ⟨14+p.val,by omega⟩)
  deriving Decidable

def PortClosed (s : Profile) (m : Fin 7 → Fin 7) (j : Fin 5) : Prop :=
  ∀ p : Fin 7,
    selection s j ⟨14+p.val,by omega⟩ = selection s j ⟨14+(m p).val,by omega⟩
  deriving Decidable

def LocallySafe (s : Profile) (j : Fin 5) : Prop :=
  (∀ i : Obs, selection s j i = true →
    active (movePair s) (observation s i)) ∧
  (∀ v : Fin 7, ∀ i k : Fin 3,
    active (movePair s) (observation s ((star v i).castAdd 7)) →
    active (movePair s) (observation s ((star v k).castAdd 7)) →
      selection s j ((star v i).castAdd 7) =
        selection s j ((star v k).castAdd 7)) ∧
  ∀ k : Fin 4, selection s j (seamKnown k) =
    selection s j (seamOutside k)
  deriving Decidable

def Updated (s : Profile) (j : Fin 5) : Prop :=
  ∀ i : Obs, gauge (gaugeIndex s j) (observation (target s j) i) =
    if selection s j i then
      L0WiredCapFinite.swap (movePair s) (observation s i) else observation s i

private def decideObservationEquality (lhs rhs : Obs → Col) :
    Decidable (∀ i, lhs i = rhs i) := inferInstance

instance instDecidableUpdated (s : Profile) (j : Fin 5) : Decidable (Updated s j) :=
  decideObservationEquality
    (fun i => gauge (gaugeIndex s j) (observation (target s j) i))
    (fun i => if selection s j i then
      L0WiredCapFinite.swap (movePair s) (observation s i) else observation s i)

theorem gauges_injective : ∀ g : Fin 6, Function.Injective (gauge g) := by
  unfold Function.Injective
  decide +kernel

def inactivePort (s : Profile) : Fin 7 :=
  ⟨byte inactivePortData s.val % 7,Nat.mod_lt _ (by decide)⟩

theorem inactivePort_inactive : ∀ s : Profile, height s ≠ 0 →
    ¬ active (movePair s) (observation s ⟨14+(inactivePort s).val,by omega⟩) := by
  decide +kernel

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
