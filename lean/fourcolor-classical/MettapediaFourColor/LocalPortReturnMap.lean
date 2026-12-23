import MettapediaFourColor.LocalChartTest

/-!
# A cubic sphere with adjacent pentagons and a closed class at their common edge

The rotation, slots and distances are reproduced by four_port.py.
-/


namespace FourColor.Augment.Local.ReturnMap
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
open GoertzelV24TwoEdgeCutMinimality

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev V := Fin 52
private def columns : Fin 3 → ℕ :=
  ![0x5eca24b5e7566e64668e541c80d29f69c6584d46195534895083ce1c62c40c2205141002040001,
    0xab1be7bafaebb29567a288a08a332381d79e6586da5975d358f41144b30d3492891871c31040c2,
    0xcb3caec70bf2b73ab1c2a9b09e57e486eb64adf75cceca5a6d5a654908a13a15123ce20c2ca185]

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

private def orientation : ℕ := 0x5969b29a11355

private def heights : ℕ := 0x6787988776577656653548876576564453443343323222122110

private def opposite : Fin 3 → ℕ :=
  ![0xaaaaa9aa699aa05a66a6a66950,
    0xaa59694a581455502525145140,
    0xa6605440198000040041400000]

private def faces : Fin 3 → ℕ :=
  ![0x8ef37b56cfa3599c35b25a88b4d6727266e43d097218731d45190213082018040,
    0x8675ad5a9b7c218d6157c2d7794ed3a39d28a208418ed38cab2852811c4501001,
    0xcc775deb71de5babe715be1325da957ca938458e7b1aa629645250638cc428462]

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

def first : Fin 5 → V := ![1,3,4,2,0]
theorem first_facial : chart.Around first := chart.follows first 0x5 (by decide +kernel)

def second : Fin 5 → V := ![3,1,6,14,11]
theorem second_facial : chart.Around second := chart.follows second 0x68 (by decide +kernel)

end FourColor.Augment.Local.ReturnMap
