import MettapediaFourColor.LocalPortRoam

/-!
# The boundary of a reachable region

Either the opening can be brought to a face outside sizes five and
six, or every missed face is isolated in the dual and surrounded by
reachable hexagons. Every edge leaving its boundary is accessible.
Only one starting field is used.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {z : Station G}

/-- A face that can be visited or shares an edge with a visited face. -/
def Near (D : Data G) (z : Station G) (u : Face D) :=
  Reached D z u ∨ ∃ m : G.Dart, left D m = u ∧ Reached D z (outer D m)

include sphere in
theorem circle (g : Geometry G) (s : Valid z) (short : ∀ i, Reached D z i → Short D i)
    (miss : ¬Reached D z u) (near : Near D z u) (at_n : left D n = u) :
    Reached D z (outer D n) := by
  obtain ⟨d,a,b⟩ := near.resolve_left miss
  let R := D.toRotationSystem
  have mem : n ∈ R.faceOrbit d := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact (on_rim _).mpr (at_n.trans a.symm)
  obtain ⟨i,rfl⟩ := (R.mem_faceOrbit.mp mem).exists_nat_pow_eq
  suffices ∀ j : ℕ, left D ((R.phi ^ j) d) = u ∧ Reached D z (outer D ((R.phi ^ j) d))
      from (this i).2
  intro j
  induction j with
  | zero => exact ⟨a,b⟩
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have t : ¬ Reached D z (left D ((R.phi ^ j) d)) := by rw [ih.1]; exact miss
    exact ⟨(advance_left _).trans ih.1,(corner sphere g s ih.2 (short _ ih.2) t).2.2⟩

open GoertzelV24FaceDualConnectedness RotationConservedFacePotential

include sphere in
theorem everywhere {P : Face D → Prop} (root : P u)
    (edge : ∀ i : G.Dart, P (left D i) → P (outer D i)) : ∀ v, P v := by
  let c : Face D → Ink := fun i => if P i then 0 else (0,1)
  have flat : IsFacePotential D.toRotationSystem 0 c := by
    intro i
    change c (left D i) + c (outer D i) = 0
    have e : P (left D i) ↔ P (outer D i) := ⟨edge i,edge i.symm⟩
    rw [ink_zero]
    simp only [c,e]
  have zero : IsFacePotential D.toRotationSystem 0 (fun _ => 0) := fun _ => zero_add _
  intro v
  have h := potentials_differ_by_constant D.toRotationSystem
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
    (orbitFaceInteriorDual_connected _ sphere.spherical.cubic
      sphere.primalConnected sphere.vertexRotationCyclic) 0 flat zero u v
  by_contra e
  simp only [c,ite_eq_left root,ite_eq_right e,add_zero] at h
  exact (by decide : ((0,1) : Ink) ≠ 0) h

include sphere in
theorem surround (g : Geometry G) (s : Valid z) (short : ∀ i, Reached D z i → Short D i)
    (miss : ¬Reached D z (left D m)) :
    Reached D z (outer D m) ∧ (rim D (outer D m)).card = 6 ∧ Hit D z (spoke D m) := by
  have root : Reached D z (left D z.1) := ⟨_,rfl,z.2,.refl⟩
  have all : ∀ i, Near D z i := by
    apply everywhere sphere (P := Near D z) (.inl root)
    intro i a
    by_cases v : Reached D z (left D i)
    · exact .inr ⟨i.symm,rfl,v⟩
    exact .inl (circle sphere g s short v a rfl)
  have b := circle sphere g s short miss (all _) (n := m) rfl
  have t := corner sphere g s b (short _ b) miss
  exact ⟨b,t.1,t.2.1⟩

include sphere in
theorem everywhere_or_long (g : Geometry G) (s : Valid z) :
    (∃ i, Reached D z i ∧ ¬Short D i) ∨
      ∀ m : G.Dart, Reached D z (left D m) ∨
        (Reached D z (outer D m) ∧ (rim D (outer D m)).card = 6 ∧ Hit D z (spoke D m)) := by
  by_cases t : ∀ i, Reached D z i → Short D i
  · exact .inr fun _ => or_iff_not_imp_left.mpr (surround sphere g s t)
  push Not at t
  obtain ⟨i,r,a,b⟩ := t
  exact .inl ⟨i,r,not_or.mpr ⟨a,b⟩⟩

end
end FourColor.Augment.Local.Port.Dual
