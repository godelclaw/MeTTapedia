import MettapediaFourColor.NativeDiskTraceClosure
import MettapediaFourColor.QuadrilateralDiagonalPorts

/-!
# A native quadrilateral's facial order agrees with its named ports

Root the actual outer face at port zero. Its four distinct source vertices
then read either zero-one-two-three or zero-three-two-one. This derives
the full ordered boundary from the disk geometry and induced four-cycle,
without choosing boundary colours.
-/
namespace FourColor.NativeQuadrilateralBoundaryOrder

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24HexFaceRungType TriangularDiskDouble EulerianSphere
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R)
  (four : (orbitFaceDarts R (outer R)).card = 4)
  (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

abbrev root := (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0).val

def position (i : Fin 4) : R.D := (R.phi ^ i.val) (root R ports boundaryPorts)

include boundaryPorts in
theorem outer_at (i : Fin 4) : dartOrbitFace R (position R ports boundaryPorts i) = outer R := by
  have same := dartOrbitFace_phi_iterate_eq R i.val (root R ports boundaryPorts)
  rw [Equiv.Perm.iterate_eq_pow] at same
  exact same.trans (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0).property

include four boundaryPorts in
theorem face_card : (R.faceOrbit (root R ports boundaryPorts)).card = 4 := by
  rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,
    (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0).property]
  exact four

include four boundaryPorts in
theorem step (i : Fin 4) : R.phi (position R ports boundaryPorts i) =
    position R ports boundaryPorts (i + 1) := by
  have period := (faceOrbit_isCycleOn R (root R ports boundaryPorts)).pow_card_apply
    (R.mem_faceOrbit_self (root R ports boundaryPorts))
  rw [face_card R four ports boundaryPorts] at period
  have returned : R.phi (R.phi (R.phi (R.phi (root R ports boundaryPorts)))) =
      root R ports boundaryPorts := by
    simpa only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply] using period
  fin_cases i <;> first | rfl | exact returned

include four boundaryPorts in
theorem injective : Function.Injective (position R ports boundaryPorts) := by
  intro i j same
  have equal := ((faceOrbit_isCycleOn R (root R ports boundaryPorts)).pow_apply_eq_pow_apply
    (R.mem_faceOrbit_self _)).mp same
  rw [face_card R four ports boundaryPorts] at equal
  exact Fin.ext (equal.eq_of_lt_of_lt i.isLt j.isLt)

include disk four boundaryPorts in
theorem vertices_injective :
    Function.Injective (fun i => R.vertOf (position R ports boundaryPorts i)) := by
  intro i j same
  have dartEqual := disk.outer_simple
    (a₁ := ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i⟩)
    (a₂ := ⟨position R ports boundaryPorts j,outer_at R ports boundaryPorts j⟩) same
  exact injective R four ports boundaryPorts (congrArg Subtype.val dartEqual)

include four boundaryPorts in
theorem ring_eq : NativeDiskTraceClosure.ring R (root R ports boundaryPorts) =
    List.ofFn (position R ports boundaryPorts) := by
  apply Eq.symm
  apply eq_orbitList_of_isCyclicChain
  · apply Hypermap.isCyclicChain_of_rel_getElem
    intro i k hi hk hik
    have hi' : i < 4 := by simpa only [List.length_ofFn] using hi
    have hk' : k < 4 := by simpa only [List.length_ofFn] using hk
    have index : (⟨k,hk'⟩ : Fin 4) = ⟨i,hi'⟩ + 1 := by
      apply Fin.ext
      exact hik
    simpa only [List.getElem_ofFn,index] using
      (step R four ports boundaryPorts ⟨i,hi'⟩).symm
  · exact List.nodup_ofFn.mpr (injective R four ports boundaryPorts)
  · simp
  · simp [List.ofFn_succ,position]

def index (i : Fin 4) : Fin 4 :=
  ((boundaryPorts _).mp
    ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i,rfl⟩).choose

theorem index_value (i : Fin 4) : ports (index R ports boundaryPorts i) =
    R.vertOf (position R ports boundaryPorts i) :=
  ((boundaryPorts _).mp
    ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i,rfl⟩).choose_spec

theorem index_zero : index R ports boundaryPorts 0 = 0 := by
  apply ports.injective
  exact (index_value R ports boundaryPorts 0).trans
    (QuadrilateralDiagonalPorts.outer_at R ports boundaryPorts 0)

include disk four boundaryPorts in
theorem index_injective : Function.Injective (index R ports boundaryPorts) := by
  intro i j same
  apply vertices_injective R disk four ports boundaryPorts
  exact (index_value R ports boundaryPorts i).symm.trans
    ((congrArg ports same).trans (index_value R ports boundaryPorts j))

include four boundaryPorts edges in
theorem index_edge (i : Fin 4) : (cycleGraph 4).Adj (index R ports boundaryPorts i)
    (index R ports boundaryPorts (i + 1)) := by
  apply (edges _ _).mp
  rw [index_value,index_value]
  exact ⟨position R ports boundaryPorts i,rfl,
    (R.vert_phi_eq_vert_alpha _).symm.trans
      (congrArg R.vertOf (step R four ports boundaryPorts i))⟩

private theorem orientations : ∀ f : Fin 4 → Fin 4, f 0 = 0 →
    Function.Injective f → (∀ i, (cycleGraph 4).Adj (f i) (f (i + 1))) →
    (∀ i, f i = i) ∨ (∀ i, f i = -i) := by decide +kernel

include disk four boundaryPorts edges in
theorem ordered :
    ((NativeDiskTraceClosure.ring R (root R ports boundaryPorts)).map R.vertOf) =
      List.ofFn ports ∨
    ((NativeDiskTraceClosure.ring R (root R ports boundaryPorts)).map R.vertOf) =
      [ports 0,ports 3,ports 2,ports 1] := by
  rw [ring_eq R four ports boundaryPorts,List.map_ofFn]
  rcases orientations (index R ports boundaryPorts) (index_zero R ports boundaryPorts)
    (index_injective R disk four ports boundaryPorts) (index_edge R four ports boundaryPorts edges)
      with forward | backward
  · left
    congr 1
    funext i
    exact (index_value R ports boundaryPorts i).symm.trans (congrArg ports (forward i))
  · right
    have reading (i : Fin 4) : R.vertOf (position R ports boundaryPorts i) = ports (-i) :=
      (index_value R ports boundaryPorts i).symm.trans (congrArg ports (backward i))
    simp only [Function.comp_def,reading,List.ofFn_succ]
    rfl

end
end FourColor.NativeQuadrilateralBoundaryOrder
