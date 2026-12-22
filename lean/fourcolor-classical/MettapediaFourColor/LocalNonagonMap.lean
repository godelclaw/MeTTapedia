import MettapediaFourColor.LocalNonagon
import MettapediaFourColor.LocalChartTest

/-!
# The two incident faces of the blocked mark

The graph has 52 vertices and 78 edges. There are 28 distinct face
labels. This gives Euler characteristic two by the face labelling law.
The two displayed walks are checked against the actual face successor.
-/

namespace FourColor.Augment.Local.Nonagon
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
open GoertzelV24TwoEdgeCutMinimality

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

instance : DecidableRel graph.Adj :=
  fun i j => inferInstanceAs (Decidable (∃ t, slot i t = j))

instance : DecidableEq ↑graph.edgeSet :=
  @Subtype.instDecidableEq (Sym2 V) _ inferInstance

private def orientation : ℕ := 0x34eb6eaaadb32

private def heights : ℕ := 0x8887765766877556554443554436655444343433322232122110

private def opposite : Fin 3 → ℕ :=
  ![0xaaaaa6a9aaa6a96aaa9a696950,
    0xaa596529496515415554514140,
    0xa5110068504040100000000000]

private def faces : Fin 3 → ℕ :=
  ![0xcea37d5298ac2519356cb313451a709c1117b9ee3b46b291241184038c0120820,
    0xc6f7ba6ed5d6332c3a37646cab52b3a226f93e0778dc56b08b50928000c508461,
    0xd6731ddefaa5719845b1bad964aa9534cd28450f438ed1ad854a88641c4329002]

private def wide : ℕ := 0x280a5
private def small : ℕ := 0x242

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

abbrev Around {n : ℕ} [NeZero n] (a : Fin n → V) := chart.Around a

/-- The nonagon and the pentagon traverse the common edge in opposite directions. -/
theorem incident : Around arc ∧ Around (fun i => side (-i)) :=
  ⟨chart.follows arc wide (by decide +kernel),
   chart.follows (fun i => side (-i)) small (by decide +kernel)⟩

end FourColor.Augment.Local.Nonagon
