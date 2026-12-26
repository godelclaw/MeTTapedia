import Mettapedia.Combinatorics.WitnessRigidity.PeelSpokes
import Mettapedia.Combinatorics.WitnessRigidity.PeelSymmetry

/-!
# Aligning an exposed Petersen edge

Use four generators, numbered from zero. The first rotates positions.
The next two permute colours. The last is a reflection accompanied
by a colour swap. Every nonzero column admits a generator decreasing
the displayed integer measure, and the reflection fixes column zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
open Petersen Finset Priced

def rowMaps : ℕ := 395136040333473891809133760129161151832631537241167762745758194830531516467962470662182544029930513093858143133032114950954819392044169322922819413758005817014159964320372162901
def colMaps : ℕ := 204096838710948835369103070480461551580911390756299380508869495640770577629874391620896905357593808128860706434539922976792744428053543188737329718365366590842241983796203172484
def distances : ℕ := 14900706167595160904628511349471311271577720

def row (j : Fin 4) (i : Idx) := digit 30 rowMaps (30*j.val + i.val)
def col (j : Fin 4) (i : Idx) := digit 30 colMaps (30*j.val + i.val)
def dist (i : Idx) := (digit 30 distances i.val).val

theorem maps : ∀ j, Relabel edge (row j) (col j) := by
  have inj : ∀ j a b, row j a = row j b → a = b := by decide +kernel
  have resp : ∀ j i x, edge i x ↔ edge (row j i) (col j x) := by decide +kernel
  exact fun j => ⟨fun {a b} => inj j a b, resp j⟩

theorem less : ∀ x, x ≠ 0 → ∃ j, dist (col j x) < dist x := by decide +kernel

theorem move : ∀ w, edge w 0 → (w = 17 ∨ w = 26) ∨ (row 3 w = 17 ∨ row 3 w = 26) := by
  decide +kernel

theorem at_zero : edge 17 0 ∧ edge 26 0 ∧ edge 27 0 ∧ edge 28 0 := by decide +kernel

theorem orient {s : Finset Idx} {w : Idx} (u : UniqueAt edge s w 0)
    (pair : w = 17 ∨ w = 26) : Aligned s := by
  obtain ⟨mem, _, priv⟩ := u
  obtain ⟨a, b, c, d⟩ := at_zero
  have eq (z : Idx) (hz : edge z 0) : z ∈ s ↔ z = w :=
    ⟨fun h => priv _ h hz, fun h => h.symm ▸ mem⟩
  rw [Aligned, eq _ d, eq _ c, eq _ b, eq _ a]
  rcases pair with rfl | rfl <;> decide

theorem align {s : Finset Idx} {k : ℕ} (ne : s.Nonempty) (empty : peel edge k s = ∅) :
    ∃ t : Finset Idx, t.card = s.card ∧ Aligned t ∧ peel edge k t = ∅ := by
  obtain ⟨w, x, e⟩ := has_edge ne empty
  obtain ⟨t, card, out, v, p⟩ := Relabel.descend maps less e empty
  rcases move v p.2.1 with good | swap
  · exact ⟨t, card, orient p good, out⟩
  · have u := (maps 3).unique p
    rw [show col 3 0 = 0 by decide] at u
    exact ⟨_, (card_image_of_injective t (maps 3).inj).trans card,
      orient u swap, (maps 3).empty_image out⟩

end Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
