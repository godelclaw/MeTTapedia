import MettapediaFourColor.NativeDiskTraceClosure

/-!
# A native pentagon's facial order agrees with its named ports

Root the actual outer face at port zero. Its five distinct source vertices
then read forward or backward around the supplied cycle. This derives
the full ordered boundary from the disk geometry and induced five-cycle,
without choosing boundary colours.
-/
namespace FourColor.NativePentagonalBoundaryOrder

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24HexFaceRungType TriangularDiskDouble EulerianSphere
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R)
  (five : (orbitFaceDarts R (outer R)).card = 5)
  (ports : Fin 5 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 5).Adj i j)

def outerDart (i : Fin 5) : OuterDart R :=
  ⟨((boundaryPorts _).mpr ⟨i,rfl⟩).choose,
    ((boundaryPorts _).mpr ⟨i,rfl⟩).choose_spec.1⟩

theorem dart_at (i : Fin 5) : R.vertOf (outerDart R ports boundaryPorts i).val = ports i :=
  ((boundaryPorts _).mpr ⟨i,rfl⟩).choose_spec.2

abbrev root := (outerDart R ports boundaryPorts 0).val

def position (i : Fin 5) : R.D := (R.phi ^ i.val) (root R ports boundaryPorts)

include boundaryPorts in
theorem outer_at (i : Fin 5) : dartOrbitFace R (position R ports boundaryPorts i) = outer R := by
  have same := dartOrbitFace_phi_iterate_eq R i.val (root R ports boundaryPorts)
  rw [Equiv.Perm.iterate_eq_pow] at same
  exact same.trans (outerDart R ports boundaryPorts 0).property

include five boundaryPorts in
theorem face_card : (R.faceOrbit (root R ports boundaryPorts)).card = 5 := by
  rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,
    (outerDart R ports boundaryPorts 0).property]
  exact five

include five boundaryPorts in
theorem step (i : Fin 5) : R.phi (position R ports boundaryPorts i) =
    position R ports boundaryPorts (i + 1) := by
  have period := (faceOrbit_isCycleOn R (root R ports boundaryPorts)).pow_card_apply
    (R.mem_faceOrbit_self (root R ports boundaryPorts))
  rw [face_card R five ports boundaryPorts] at period
  have returned : R.phi (R.phi (R.phi (R.phi (R.phi (root R ports boundaryPorts))))) =
      root R ports boundaryPorts := by
    simpa only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply] using period
  fin_cases i <;> first | rfl | exact returned

include five boundaryPorts in
theorem injective : Function.Injective (position R ports boundaryPorts) := by
  intro i j same
  have equal := ((faceOrbit_isCycleOn R (root R ports boundaryPorts)).pow_apply_eq_pow_apply
    (R.mem_faceOrbit_self _)).mp same
  rw [face_card R five ports boundaryPorts] at equal
  exact Fin.ext (equal.eq_of_lt_of_lt i.isLt j.isLt)

include disk five boundaryPorts in
theorem vertices_injective :
    Function.Injective (fun i => R.vertOf (position R ports boundaryPorts i)) := by
  intro i j same
  have dartEqual := disk.outer_simple
    (a₁ := ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i⟩)
    (a₂ := ⟨position R ports boundaryPorts j,outer_at R ports boundaryPorts j⟩) same
  exact injective R five ports boundaryPorts (congrArg Subtype.val dartEqual)

include five boundaryPorts in
theorem ring_eq : NativeDiskTraceClosure.ring R (root R ports boundaryPorts) =
    List.ofFn (position R ports boundaryPorts) := by
  apply Eq.symm
  apply eq_orbitList_of_isCyclicChain
  · apply Hypermap.isCyclicChain_of_rel_getElem
    intro i k hi hk hik
    have hi' : i < 5 := by simpa only [List.length_ofFn] using hi
    have hk' : k < 5 := by simpa only [List.length_ofFn] using hk
    have index : (⟨k,hk'⟩ : Fin 5) = ⟨i,hi'⟩ + 1 := by
      apply Fin.ext
      exact hik
    simpa only [List.getElem_ofFn,index] using
      (step R five ports boundaryPorts ⟨i,hi'⟩).symm
  · exact List.nodup_ofFn.mpr (injective R five ports boundaryPorts)
  · simp
  · simp [List.ofFn_succ,position]

def index (i : Fin 5) : Fin 5 :=
  ((boundaryPorts _).mp
    ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i,rfl⟩).choose

theorem index_value (i : Fin 5) : ports (index R ports boundaryPorts i) =
    R.vertOf (position R ports boundaryPorts i) :=
  ((boundaryPorts _).mp
    ⟨position R ports boundaryPorts i,outer_at R ports boundaryPorts i,rfl⟩).choose_spec

theorem index_zero : index R ports boundaryPorts 0 = 0 := by
  apply ports.injective
  exact (index_value R ports boundaryPorts 0).trans
    (dart_at R ports boundaryPorts 0)

include disk five boundaryPorts in
theorem index_injective : Function.Injective (index R ports boundaryPorts) := by
  intro i j same
  apply vertices_injective R disk five ports boundaryPorts
  exact (index_value R ports boundaryPorts i).symm.trans
    ((congrArg ports same).trans (index_value R ports boundaryPorts j))

include five boundaryPorts edges in
theorem index_edge (i : Fin 5) : (cycleGraph 5).Adj (index R ports boundaryPorts i)
    (index R ports boundaryPorts (i + 1)) := by
  apply (edges _ _).mp
  rw [index_value,index_value]
  exact ⟨position R ports boundaryPorts i,rfl,
    (R.vert_phi_eq_vert_alpha _).symm.trans
      (congrArg R.vertOf (step R five ports boundaryPorts i))⟩

private theorem neighbours (a b : Fin 5) (edge : (cycleGraph 5).Adj a b) :
    b = a - 1 ∨ b = a + 1 := by
  have member : b ∈ (cycleGraph 5).neighborSet a := edge
  rw [cycleGraph_neighborSet] at member
  exact member

private theorem forward_indices (f : Fin 5 → Fin 5) (zero : f 0 = 0)
    (injective : Function.Injective f)
    (edge : ∀ i, (cycleGraph 5).Adj (f i) (f (i + 1))) (one : f 1 = 1) :
    ∀ i, f i = i := by
  have twoOptions := neighbours 1 (f 2) (by simpa only [one,Fin.reduceAdd] using edge 1)
  change f 2 = 0 ∨ f 2 = 2 at twoOptions
  have two : f 2 = 2 := twoOptions.resolve_left (fun same =>
    (by decide : (2 : Fin 5) ≠ 0) (injective (same.trans zero.symm)))
  have threeOptions := neighbours 2 (f 3) (by simpa only [two,Fin.reduceAdd] using edge 2)
  change f 3 = 1 ∨ f 3 = 3 at threeOptions
  have three : f 3 = 3 := threeOptions.resolve_left (fun same =>
    (by decide : (3 : Fin 5) ≠ 1) (injective (same.trans one.symm)))
  have fourOptions := neighbours 3 (f 4) (by simpa only [three,Fin.reduceAdd] using edge 3)
  change f 4 = 2 ∨ f 4 = 4 at fourOptions
  have fourth : f 4 = 4 := fourOptions.resolve_left (fun same =>
    (by decide : (4 : Fin 5) ≠ 2) (injective (same.trans two.symm)))
  intro i
  fin_cases i <;> assumption

private theorem orientations (f : Fin 5 → Fin 5) (zero : f 0 = 0)
    (injective : Function.Injective f)
    (edge : ∀ i, (cycleGraph 5).Adj (f i) (f (i + 1))) :
    (∀ i, f i = i) ∨ (∀ i, f i = -i) := by
  have first := neighbours 0 (f 1) (by simpa only [zero,Fin.reduceAdd] using edge 0)
  change f 1 = 4 ∨ f 1 = 1 at first
  rcases first with backward | forward
  · right
    have negEdge (i : Fin 5) : (cycleGraph 5).Adj (-f i) (-f (i + 1)) := by
      have before := edge i
      simp only [cycleGraph_adj,neg_sub_neg] at before ⊢
      exact before.symm
    have negative := forward_indices (fun i => -f i) (by simp [zero])
      (fun i j same => injective (neg_injective same)) negEdge (by rw [backward]; rfl)
    intro i
    simpa only [neg_neg] using congrArg Neg.neg (negative i)
  · exact Or.inl (forward_indices f zero injective edge forward)

/-- A rooted injective reading of a five-cycle has one of its two cyclic orientations. -/
theorem cyclic_indices (f : Fin 5 → Fin 5) (zero : f 0 = 0)
    (injective : Function.Injective f)
    (edge : ∀ i, (cycleGraph 5).Adj (f i) (f (i + 1))) :
    (∀ i, f i = i) ∨ (∀ i, f i = -i) :=
  orientations f zero injective edge

include disk five boundaryPorts edges in
theorem ordered :
    ((NativeDiskTraceClosure.ring R (root R ports boundaryPorts)).map R.vertOf) =
      List.ofFn ports ∨
    ((NativeDiskTraceClosure.ring R (root R ports boundaryPorts)).map R.vertOf) =
      [ports 0,ports 4,ports 3,ports 2,ports 1] := by
  rw [ring_eq R five ports boundaryPorts,List.map_ofFn]
  rcases orientations (index R ports boundaryPorts) (index_zero R ports boundaryPorts)
    (index_injective R disk five ports boundaryPorts) (index_edge R five ports boundaryPorts edges)
      with forward | backward
  · left
    congr 1
    funext i
    exact (index_value R ports boundaryPorts i).symm.trans (congrArg ports (forward i))
  · right
    have reading (i : Fin 5) : R.vertOf (position R ports boundaryPorts i) = ports (-i) :=
      (index_value R ports boundaryPorts i).symm.trans (congrArg ports (backward i))
    simp only [Function.comp_def,reading,List.ofFn_succ]
    rfl

end
end FourColor.NativePentagonalBoundaryOrder
