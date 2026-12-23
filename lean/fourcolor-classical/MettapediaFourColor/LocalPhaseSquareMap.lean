import MettapediaFourColor.LocalChartTest

/-!
# The sphere for two independent phase changes

A 52-vertex cubic graph with a specified pentagon at 9--21.
The adjacency and rotation fields are reproduced by conflict_switch.py.
-/

namespace FourColor.Augment.Local.PhaseSquare
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
open GoertzelV24TwoEdgeCutMinimality

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev V := Fin 52
private def columns : Fin 3 → ℕ :=
  ![0x62ca64b607d77689928e539e34a6de6995156596965132552103c718b3040c2205141002040001,
    0xab1be7bafaebb29a969a746184c8df82069b71d6d76185174114922cd38d3892891871c31040c2,
    0xcb3caec70bf2b73c6ac299b09dc92eb64ae285f7b3b2871d5a89534658e23e255340f20c2ca185]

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

private def orientation : ℕ := 0x593b6ab423355

private def heights : ℕ := 0x6787988776756657536887645765644534433443323222122110

private def opposite : Fin 3 → ℕ :=
  ![0xaaaaaaaaa9aa41699a96a66950,
    0xaa59565a654551409494145140,
    0xa6605040240200100501400000]

private def faces : Fin 3 → ℕ :=
  ![0x96f58bdaf0ac5cd6395361176a4de97d1e88212f434e63a8a5190213082018040,
    0x8eb39cdebb83b51cb1d85af14bd2af5be724450831dc71958b2852811c4501001,
    0xd4b76de772deb2ec6596c2677ada0b9d691935f06b94d531645250638cc428462]

private def ports : ℕ := 0x29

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

def pent : Fin 5 → V := ![9,10,34,28,21]
theorem facial : chart.Around pent := chart.follows pent ports (by decide +kernel)

end FourColor.Augment.Local.PhaseSquare
