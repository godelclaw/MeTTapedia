import MettapediaFourColor.CycleFaceShores
import MettapediaFourColor.EulerianFourStar

/-!
# A blocked core fold supplies a native triangle separator

At a four-valent vertex of an actual simple spherical triangulation,
an edge between the core and its opposite neighbour forces the other
two rim vertices onto different shores. The original face-side potential
supplies the split; both induced rotations are smaller spherical maps.
-/
namespace FourColor.BlockedCoreTriangle

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart)

local notation "R" => rotation.toRotationSystem
local notation "n" => neighbour R d

theorem spoke_edge (i : Fin 4) : G.Adj d.fst (n i) := by
  have edge := (spoke R d i).adj
  change G.Adj ((R).vertOf (spoke R d i)) (n i) at edge
  rwa [spoke_source] at edge

def triangle (chord : G.Adj (n 0) (n 2)) : G.Walk d.fst d.fst :=
  .cons (spoke_edge rotation d 0) (.cons chord (.cons (spoke_edge rotation d 2).symm .nil))

theorem rim (chord : G.Adj (n 0) (n 2)) :
    CycleFaceShores.rim (triangle rotation d chord) = {d.fst,n 0,n 2} := by
  ext v
  simp [CycleFaceShores.rim,triangle]
  tauto

theorem cycle (chord : G.Adj (n 0) (n 2)) : (triangle rotation d chord).IsCycle := by
  have h0 := neighbour_away R d 0
  have h2 := neighbour_away R d 2
  change n 0 ≠ d.fst at h0
  change n 2 ≠ d.fst at h2
  simp [triangle,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
    h0,h2,h0.symm,h2.symm,chord.ne]

variable (four : EulerianSphere.degree rotation.toRotationSystem d.fst = 4)

include sphere four in
theorem neighbour_injective : Function.Injective (n) := by
  intro i j same
  apply spoke_injective R d (EulerianSphere.ofSimple rotation sphere) four
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (spoke_source R d i).trans (spoke_source R d j).symm
  · exact same

include sphere four in
theorem supplied_cut (minimum : ∀ v, 3 ≤ G.degree v) (chord : G.Adj (n 0) (n 2)) :
    ∃ left right, Nonempty (IntrinsicSphericalAssembly.NativeCut G rotation left right) ∧
      left ∩ right = {d.fst,n 0,n 2} ∧
      ((n 1 ∈ left ∧ n 1 ∉ right ∧ n 3 ∈ right ∧ n 3 ∉ left) ∨
       (n 3 ∈ left ∧ n 3 ∉ right ∧ n 1 ∈ right ∧ n 1 ∉ left)) := by
  let p := triangle rotation d chord
  have geometry := EulerianSphere.ofSimple rotation sphere
  have injective := neighbour_injective rotation sphere d four
  have off1 : (reverse R d 1).fst ∉ CycleFaceShores.rim p := by
    rw [rim rotation d chord]
    change n 1 ∉ ({d.fst,n 0,n 2} : Finset V)
    have distinct10 := injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    have distinct12 := injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    have away : n 1 ≠ d.fst := neighbour_away R d 1
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
      And.intro away (And.intro distinct10 distinct12)
  have off3 : (reverse R d 3).fst ∉ CycleFaceShores.rim p := by
    rw [rim rotation d chord]
    change n 3 ∉ ({d.fst,n 0,n 2} : Finset V)
    have distinct30 := injective.ne (show (3 : Fin 4) ≠ 0 by decide)
    have distinct32 := injective.ne (show (3 : Fin 4) ≠ 2 by decide)
    have away : n 3 ≠ d.fst := neighbour_away R d 3
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
      And.intro away (And.intro distinct30 distinct32)
  have clique : G.IsClique (CycleFaceShores.rim p : Set V) := by
    rw [rim rotation d chord]
    intro u hu v hv different
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals
      first
      | exact (different rfl).elim
      | exact spoke_edge rotation d 0
      | exact spoke_edge rotation d 2
      | exact (spoke_edge rotation d 0).symm
      | exact (spoke_edge rotation d 2).symm
      | exact chord
      | exact chord.symm
  have small : (CycleFaceShores.rim p).card ≤ 3 := by
    rw [rim rotation d chord]
    exact Finset.card_le_three
  obtain ⟨side,_,separates,_,_⟩ := NativeSphericalCycleCut.exists_cut rotation sphere minimum
    p (cycle rotation d chord)
  have cuts : ∀ e : G.Dart, e.edge ∈ p.edges ↔
      (side (dartOrbitFace R e) ∧ ¬ side (dartOrbitFace R e.symm)) ∨
      (side (dartOrbitFace R e.symm) ∧ ¬ side (dartOrbitFace R e)) := separates
  have thirdAbsent : (spoke R d 3).edge ∉ p.edges := fun member =>
    off3 (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges member))
  have third := CycleFaceShores.off_edge rotation p side cuts (spoke R d 3) thirdAbsent
  change side (dartOrbitFace R (spoke R d 3)) ↔ side (dartOrbitFace R (reverse R d 3)) at third
  have face1 : dartOrbitFace R (reverse R d 1) = dartOrbitFace R (spoke R d 2) := by
    have same := dartOrbitFace_phi_eq R (reverse R d 1)
    rw [face_reverse R d geometry four 1] at same
    exact same.symm
  have face2 : dartOrbitFace R (reverse R d 2) = dartOrbitFace R (spoke R d 3) := by
    have same := dartOrbitFace_phi_eq R (reverse R d 2)
    rw [face_reverse R d geometry four 2] at same
    exact same.symm
  have secondMember : (spoke R d 2).edge ∈ p.edges := by
    unfold SimpleGraph.Dart.edge
    rw [show (spoke R d 2).toProd = (d.fst,n 2) from
      Prod.ext (spoke_source R d 2) rfl]
    simp [p,triangle,Sym2.eq_swap]
  have different := (cuts (spoke R d 2)).mp secondMember
  change (side (dartOrbitFace R (spoke R d 2)) ∧ ¬ side (dartOrbitFace R (reverse R d 2))) ∨
    (side (dartOrbitFace R (reverse R d 2)) ∧ ¬ side (dartOrbitFace R (spoke R d 2))) at different
  rw [← face1,face2] at different
  let left := CycleFaceShores.left rotation p side
  let right := CycleFaceShores.right rotation p side
  have seam : left ∩ right = {d.fst,n 0,n 2} :=
    (CycleFaceShores.intersection rotation sphere p side cuts).trans (rim rotation d chord)
  rcases different with forward | backward
  · have ai := forward.1
    have bo : ¬ side (dartOrbitFace R (reverse R d 3)) := third.not.mp forward.2
    have split := CycleFaceShores.proper_split rotation sphere p side cuts clique small
      (reverse R d 1) (reverse R d 3) off1 off3 ai bo
    refine ⟨left,right,⟨IntrinsicSphericalAssembly.cut_of_split G rotation sphere split⟩,seam,
      Or.inl ⟨?_,?_,?_,?_⟩⟩
    · exact (CycleFaceShores.left_iff rotation sphere p side cuts _ off1).mpr ai
    · exact fun h => ((CycleFaceShores.right_iff rotation sphere p side cuts _ off1).mp h) ai
    · exact (CycleFaceShores.right_iff rotation sphere p side cuts _ off3).mpr bo
    · exact fun h => bo ((CycleFaceShores.left_iff rotation sphere p side cuts _ off3).mp h)
  · have bi := third.mp backward.1
    have ao := backward.2
    have split := CycleFaceShores.proper_split rotation sphere p side cuts clique small
      (reverse R d 3) (reverse R d 1) off3 off1 bi ao
    refine ⟨left,right,⟨IntrinsicSphericalAssembly.cut_of_split G rotation sphere split⟩,seam,
      Or.inr ⟨?_,?_,?_,?_⟩⟩
    · exact (CycleFaceShores.left_iff rotation sphere p side cuts _ off3).mpr bi
    · exact fun h => ((CycleFaceShores.right_iff rotation sphere p side cuts _ off3).mp h) bi
    · exact (CycleFaceShores.right_iff rotation sphere p side cuts _ off1).mpr ao
    · exact fun h => ao ((CycleFaceShores.left_iff rotation sphere p side cuts _ off1).mp h)

end
end FourColor.BlockedCoreTriangle
