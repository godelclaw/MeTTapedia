import MettapediaFourColor.OctahedralJunctionMesh
import MettapediaFourColor.TwoChordReflectedModes
import MettapediaFourColor.MixedCapRepair
import MettapediaFourColor.PortedSphereColouring

/-!
# A supplied joint field at four interacting frontiers

Coordinate parity colours the punctured octahedron. Interchanging colours
one and two in the two horizontal layers z=-4 and z=4 gives a proper mesh
field whose four equatorial observations are exactly the two reflected
cap modes. The polar disks use the previously proved even-wheel repair.
There is one complete resulting field, with no successful-choice premise.
-/

namespace FourColor.OctahedralJunctionSelection

open SimpleGraph Color PortedSphereData OctahedralJunctionMesh
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

abbrev M := OctahedralJunctionMesh.certified

def parity (u : V) : Color := Color.ofBits
  (decide (coordinate u 0 % 2 = 1)) (decide (coordinate u 1 % 2 = 1))
def coreValue (u : V) : Color :=
  if coordinate u 2 = -4 ∨ coordinate u 2 = 4
  then Equiv.swap c1 c2 (parity u) else parity u

theorem core_proper (u v : V) (edge : v ∈ inner u) : coreValue u ≠ coreValue v := by
  have checked : ∀ u : V, (inner u).all (fun v => decide (coreValue u ≠ coreValue v)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp (checked u)) v edge)

def mode (p : Port) : Bool := decide (p.val = 1 ∨ p.val = 2)
def rename (p : Port) (c : Color) : Color :=
  if p.val < 2 then
    match c with | .c0 => c0 | .c1 => c3 | .c2 => c1 | .c3 => c2
  else match c with | .c0 => c0 | .c1 => c3 | .c2 => c2 | .c3 => c1
theorem rename_bijective : ∀ p : Port, Function.Bijective (rename p) := by decide +kernel

noncomputable section

def palette (p : Port) : Color ≃ Color := Equiv.ofBijective (rename p) (rename_bijective p)

theorem equatorial_profile : ∀ p : Port, p.val < 4 → ∀ c : AnnularCapData.Column,
    rename p c0 ≠ coreValue (ring p c) ∧
      rename p (TwoChordReflectedModes.signal (mode p) (BinaryBoundaryAnnulus.freeIndex c)) ≠
        coreValue (ring p c) := by decide +kernel

theorem polar_profile : ∀ p : Port, 4 ≤ p.val → ∀ c : AnnularCapData.Column,
    c1 ≠ coreValue (ring p c) ∧ c2 ≠ coreValue (ring p c) := by decide +kernel

def smallValue (v : Fin 9) : Color := if v = 0 then c1 else c2
def smallField : CoupledCapTemplates.collapsed.graph.Coloring Color := .mk smallValue (by
  change ∀ u v : Fin 9, CoupledCapTemplates.collapsed.graph.Adj u v →
    smallValue u ≠ smallValue v
  decide +kernel)

def wheelField : (MixedCapFamily.cap .wheel).graph.Coloring Color :=
  Classical.choose (MixedCapFamily.repairs .wheel false smallField)
theorem wheel_fixed (v : CappedAnnulus.Cap (MixedCapFamily.cap .wheel))
    (outside : v ∉ MixedCapFamily.active .wheel) :
    wheelField v = smallField ((MixedCapFamily.projection .wheel).value false v) :=
  Classical.choose_spec (MixedCapFamily.repairs .wheel false smallField) v outside

theorem wheel_profile (v : CappedAnnulus.Cap (MixedCapFamily.cap .wheel))
    (c : AnnularCapData.Column) (attached : (MixedCapFamily.cap .wheel).attach false v c) :
    wheelField v = c1 ∨ wheelField v = c2 := by
  rw [wheel_fixed v (MixedCapFamily.unattached .wheel false v c attached)]
  change smallValue _ = c1 ∨ smallValue _ = c2
  unfold smallValue
  split <;> simp

def caps (p : Port) : AnnularCapData.Certified :=
  if p.val < 4 then TwoChordCap.certified else MixedCapFamily.cap .wheel
def capField (p : Port) : (caps p).graph.Coloring Color :=
  if h : p.val < 4 then
    (show (caps p).graph.Coloring Color from by
      rw [caps,if_pos h]
      exact TwoChordReflectedModes.renamed (mode p) (palette p))
  else (show (caps p).graph.Coloring Color from by rw [caps,if_neg h]; exact wheelField)

theorem locked_compatible (p : Port) (equatorial : p.val < 4) (v : TwoChordCap.Cap)
    (c : AnnularCapData.Column) (attached : TwoChordCap.certified.attach false v c) :
    TwoChordReflectedModes.renamed (mode p) (palette p) v ≠ coreValue (ring p c) := by
  rcases TwoChordReflectedModes.renamed_profile (mode p) (palette p) v c attached with same | same
  · rw [same]; exact (equatorial_profile p equatorial c).1
  · rw [same]; exact (equatorial_profile p equatorial c).2

theorem wheel_compatible (p : Port) (polar : 4 ≤ p.val)
    (v : CappedAnnulus.Cap (MixedCapFamily.cap .wheel)) (c : AnnularCapData.Column)
    (attached : (MixedCapFamily.cap .wheel).attach false v c) :
    wheelField v ≠ coreValue (ring p c) := by
  rcases wheel_profile v c attached with same | same
  · rw [same]; exact (polar_profile p polar c).1
  · rw [same]; exact (polar_profile p polar c).2

theorem compatible (p : Port) (v : Fin (caps p).size) (c : AnnularCapData.Column)
    (attached : (caps p).attach false v c) : capField p v ≠ coreValue (ring p c) := by
  fin_cases p
  · exact locked_compatible 0 (by decide) v c attached
  · exact locked_compatible 1 (by decide) v c attached
  · exact locked_compatible 2 (by decide) v c attached
  · exact locked_compatible 3 (by decide) v c attached
  · exact wheel_compatible 4 (by decide) v c attached
  · exact wheel_compatible 5 (by decide) v c attached

def colouring : (PortedSphereAssembly.graph M caps).Coloring Color :=
  PortedSphereAssembly.colouring M caps coreValue core_proper capField compatible

end
end FourColor.OctahedralJunctionSelection
