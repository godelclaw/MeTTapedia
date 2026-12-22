import MettapediaFourColor.LocalChartTest

/-!
# A common edge between pentagons on a sphere with 52 vertices

The graph comes from the modified triangulation in twin_cut.py. Its 28 face
labels certify Euler characteristic two by the face labelling law.
The two displayed walks are checked against the actual face successor.
-/

namespace FourColor.Augment.Local.TwinCut
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
open GoertzelV24TwoEdgeCutMinimality

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev V := Fin 52
private def columns : Fin 3 → ℕ :=
  ![0xab09ec960adf76861759289084e35e70b69b2952165544d11cf18c14c244243081185000043001,
    0xb71a6fba3b2da29aaa9a49258a379f82071d6596976185d351148f40d38e28b2c72071820840c4,
    0xcb3cb2c2fcf0b73c6bc67be6ba58eeb21adf71d6e9a276965665244a285079b3594d13cc289205]

def slot (i : V) (t : Fin 3) : V :=
  ⟨((columns t >>> (6*i.val)) % 64) % 52, Nat.mod_lt _ (by decide)⟩

def select (a : ℕ) (i : V) : V :=
  slot i ⟨((a >>> (2*i.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

def graph : SimpleGraph V where
  Adj i j := ∃ k, slot i k = j
  symm := by
    have r : ∀ i k, ∃ t, slot (slot i k) t = i := by decide +kernel
    constructor
    rintro i j ⟨k,rfl⟩
    exact r i k
  loopless := by
    have r : ∀ i k, slot i k ≠ i := by decide +kernel
    constructor
    rintro i ⟨k,h⟩
    exact r i k h

theorem cover : Covers graph slot := fun ⦃_ _⦄ h => h

instance : DecidableRel graph.Adj :=
  fun i j => inferInstanceAs (Decidable (∃ t, slot i t = j))

instance : DecidableEq ↑graph.edgeSet :=
  @Subtype.instDecidableEq (Sym2 V) _ inferInstance

private def orientation : ℕ := 0x9dd75aaadb11

private def heights : ℕ := 0x8767667768775454545665554436655443332342433232112210

private def opposite : Fin 3 → ℕ :=
  ![0xaaaa9aaaa9aaa96aaa9a6a5950,
    0xaaa594a5594595415554514110,
    0xa4540511401004000000000000]

private def faces : Fin 3 → ℕ :=
  ![0xd6f1bbdb3484a32736ebab12aa2a131c1117b9ee3b4cb0952520c823982019040,
    0xce236b569bcea59c617865eb6556749a26f93e07799c16b0ab511281084500001,
    0xdeb58c5f76a67508bb0dbad95b268a54c728450f438ed32d814a8a341cc121462]

private def front : ℕ := 0x1a
private def back : ℕ := 0x1a0

def home (i : V) : ℕ := (heights >>> (4*i.val)) % 16
def reverseSlot (i : V) (t : Fin 3) : Fin 3 :=
  ⟨((opposite t >>> (2 * i.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

def label (d : Chart.D V) : Fin 28 :=
  ⟨((faces d.2 >>> (5*d.1.val)) % 32) % 28, Nat.mod_lt _ (by decide)⟩

def chart : Chart graph where
  port := slot
  back := reverseSlot
  clockwise := fun v => orientation.testBit v.val
  start := 0
  adj := fun _ _ => Iff.rfl
  inj := by unfold Function.Injective; decide +kernel
  reverse := by decide +kernel

theorem connected : graph.Connected := by
  have drop : ∀ i, i = 0 ∨ ∃ t, home (slot i t) < home i := by decide +kernel
  exact chart.connected_by home drop

theorem geometry : Geometry graph := by
  have tri : ∀ i a b c, slot (slot (slot i a) b) c ≠ i := by decide +kernel
  have quad : ∀ i a b c d,
      slot (slot i a) b = slot (slot i c) d → i ≠ slot (slot i a) b →
      slot i a = slot i c := by decide +kernel
  exact chart.geometry_of_slots connected (by simp [V]) tri quad

theorem spherical : BridgelessSphericalCubicMapData chart.data.toRotationSystem := by
  have passes : ∀ i t, label (chart.spin (chart.flip (i,t))) = label (i,t) := by
    decide +kernel
  have differs : ∀ i t, label (i,t) ≠ label (chart.flip (i,t)) := by decide +kernel
  have seen : ∀ k, ∃ i t, label (i,t) = k := by decide +kernel
  refine chart.spherical label (fun d => passes d.1 d.2) (fun d => differs d.1 d.2)
    ?_ (by simp [V]) connected
  intro k
  obtain ⟨i,t,e⟩ := seen k
  exact ⟨(i,t),e⟩

def north : Fin 5 → V := ![6,17,20,19,7]
def south : Fin 5 → V := ![17,6,5,15,18]

theorem incident : chart.Around north ∧ chart.Around south :=
  ⟨chart.follows north front (by decide +kernel),
   chart.follows south back (by decide +kernel)⟩

end FourColor.Augment.Local.TwinCut
