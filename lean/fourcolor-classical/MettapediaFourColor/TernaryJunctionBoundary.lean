import MettapediaFourColor.PortedSphereCap
import MettapediaFourColor.PortedSphereOpenColouring
import MettapediaFourColor.CapModeWitness
import MettapediaFourColor.OctahedralJunctionSelection

/-!
# One ternary junction preserves the reflected boundary modes

Three complete child witnesses meet the four-frontier mesh field. The
two polar holes use the even-wheel repair. Exposing the fourth equatorial
hole and rotating its ordered columns gives another complete witness in
either reflected mode. No child observations are selected independently.
-/

namespace FourColor.TernaryJunctionBoundary

open SimpleGraph Color AnnularCapData PortedSphereData CapModeWitness
open OctahedralJunctionSelection
set_option backward.isDefEq.respectTransparency false

abbrev CapData := AnnularCapData.Certified
def disks (A B C : CapData) : Fin 5 → CapData :=
  ![A,B,C,MixedCapFamily.cap .wheel,MixedCapFamily.cap .wheel]
def turn (mode : Bool) : Column := if mode then 0 else 14

def normalValue : Color → Color
  | .c0 => c1 | .c1 => c3 | .c2 => c2 | .c3 => c0
theorem normal_bijective : Function.Bijective normalValue := by decide +kernel

noncomputable section

def normal : Color ≃ Color := Equiv.ofBijective normalValue normal_bijective
def renamed {A : CapData} (p : Port) (F : A.graph.Coloring Color) : A.graph.Coloring Color :=
  .mk (fun v => normal (palette p (F v))) (fun edge same =>
    F.valid edge ((palette p).injective (normal.injective same)))
def polarField : (MixedCapFamily.cap .wheel).graph.Coloring Color :=
  .mk (fun v => normal (wheelField v)) (fun edge same => wheelField.valid edge (normal.injective same))

variable {A B C : CapData}

def fields (a : Witness A true) (b : Witness B true) (c : Witness C false) :
    (p : Fin 5) → (disks A B C p).graph.Coloring Color :=
  Fin.cases (renamed 1 a.field)
    (Fin.cases (renamed 2 b.field)
      (Fin.cases (renamed 3 c.field)
        (Fin.cases polarField (Fin.cases polarField (fun i => Fin.elim0 i)))))

theorem child_compatible {D : CapData} (p : Port) (bound : p.val < 4)
    (w : Witness D (OctahedralJunctionSelection.mode p)) (v : Fin D.size) (c : Column)
    (attached : D.attach false v c) :
    renamed p w.field v ≠ normal (coreValue (OctahedralJunctionMesh.ring p c)) := by
  intro same
  have equal := normal.injective same
  rcases w.boundary v c attached with at_rigid | at_free
  · rw [at_rigid] at equal
    exact (equatorial_profile p bound c).1 equal
  · rw [at_free] at equal
    exact (equatorial_profile p bound c).2 equal

theorem polar_compatible (p : Port) (bound : 4 ≤ p.val)
    (v : CappedAnnulus.Cap (MixedCapFamily.cap .wheel)) (c : Column)
    (attached : (MixedCapFamily.cap .wheel).attach false v c) :
    polarField v ≠ normal (coreValue (OctahedralJunctionMesh.ring p c)) :=
  fun same => wheel_compatible p bound v c attached (normal.injective same)

theorem fields_compatible (a : Witness A true) (b : Witness B true) (c : Witness C false)
    (p : Fin 5) (v : Fin (disks A B C p).size) (column : Column)
    (attached : (disks A B C p).attach false v column) :
    fields a b c p v ≠ normal (coreValue (OctahedralJunctionMesh.ring p.succ column)) := by
  fin_cases p
  · exact child_compatible 1 (by decide) a v column attached
  · exact child_compatible 2 (by decide) b v column attached
  · exact child_compatible 3 (by decide) c v column attached
  · exact polar_compatible 4 (by decide) v column attached
  · exact polar_compatible 5 (by decide) v column attached

def openField (a : Witness A true) (b : Witness B true) (c : Witness C false) :
    (PortedSphereOpen.graph M (disks A B C)).Coloring Color :=
  PortedSphereOpen.colouring M (disks A B C) (fun u => normal (coreValue u))
    (fun u v edge same => core_proper u v edge (normal.injective same))
    (fields a b c) (fields_compatible a b c)

def cap (A B C : CapData) (mode : Bool) : CapData :=
  PortedSphereCap.certified M (disks A B C) (turn mode)

def field (mode : Bool) (a : Witness A true) (b : Witness B true) (c : Witness C false) :
    (cap A B C mode).graph.Coloring Color :=
  .mk (fun v => openField a b c ((PortedSphereCap.index M (disks A B C)).symm v))
    (fun edge => (openField a b c).valid edge)

theorem root_profile : ∀ mode : Bool, ∀ c : Column,
    (normalValue (coreValue (OctahedralJunctionMesh.ring 0
      (PortedSphereOpen.rootColumn (turn mode) false c+15))) = c0 ∨
      normalValue (coreValue (OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (turn mode) false c+15))) =
          signal mode (BinaryBoundaryAnnulus.freeIndex c)) ∧
    (normalValue (coreValue (OctahedralJunctionMesh.ring 0
      (PortedSphereOpen.rootColumn (turn mode) false c))) = c0 ∨
      normalValue (coreValue (OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (turn mode) false c))) =
          signal mode (BinaryBoundaryAnnulus.freeIndex c)) := by decide +kernel

theorem boundary_profile (mode : Bool) (a : Witness A true) (b : Witness B true)
    (c : Witness C false) : Profile (cap A B C mode) mode (field mode a b c) := by
  intro v column attached
  change PortedSphereOpen.attach M (disks A B C) (turn mode) false
    ((PortedSphereCap.index M (disks A B C)).symm v) column at attached
  change openField a b c ((PortedSphereCap.index M (disks A B C)).symm v) = c0 ∨
    openField a b c ((PortedSphereCap.index M (disks A B C)).symm v) =
      signal mode (BinaryBoundaryAnnulus.freeIndex column)
  rcases (PortedSphereOpen.boundary_adjacent M (disks A B C) (turn mode) false _ column).mpr
    attached with same | same
  · rw [same]
    exact (root_profile mode column).1
  · rw [same]
    exact (root_profile mode column).2

def witness (mode : Bool) (a : Witness A true) (b : Witness B true) (c : Witness C false) :
    Witness (cap A B C mode) mode := ⟨field mode a b c,boundary_profile mode a b c⟩

theorem size (A B C : CapData) (mode : Bool) :
    (cap A B C mode).size = 226+A.size+B.size+C.size := by
  rw [cap,PortedSphereCap.size]
  simp only [disks,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change 176+(A.size+(B.size+(C.size+(25+(25+0))))) = 226+A.size+B.size+C.size
  omega

end
end FourColor.TernaryJunctionBoundary
