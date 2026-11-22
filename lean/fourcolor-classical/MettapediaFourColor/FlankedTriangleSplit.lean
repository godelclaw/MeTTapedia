import MettapediaFourColor.CycleFaceShores
import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# An actual nonfacial triangle supplies its proper vertex shores

The two neighbours flanking its first edge are off the triangle. Their
face observations lie on opposite sides of the cycle cut. They therefore
witness a proper clique separation, with the exact original triangle as
the shared boundary. No colouring or separator hypothesis is supplied.
-/
namespace FourColor.FlankedTriangleSplit

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open ExceptionalOverlap ExceptionalCoreOrientation CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (tri : Triangular rotation) (minimum : ∀ v, 3 ≤ G.degree v)
  (a b c l r : V) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
  (leftCorner : Corner rotation a l b) (rightCorner : Corner rotation a b r)
  (notLeft : c ≠ l) (notRight : c ≠ r)

def triangle : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))

omit [Fintype V] in
theorem rim : CycleFaceShores.rim (triangle a b c ab bc ca) = {a,b,c} := by
  ext v
  simp [CycleFaceShores.rim,triangle]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem cycle : (triangle a b c ab bc ca).IsCycle := by
  simp [triangle,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
    ab.ne,bc.ne,ca.ne,ab.ne.symm,ca.ne.symm]

include sphere tri minimum ab bc ca leftCorner rightCorner notLeft notRight in
theorem supplied : ∃ left right, Split G Finset.univ left right ∧ left ∩ right = {a,b,c} := by
  let R := rotation.toRotationSystem
  let p := triangle a b c ab bc ca
  let e : G.Dart := ⟨(a,b),ab⟩
  let x : G.Dart := ⟨(a,l),leftCorner.1⟩
  let y : G.Dart := ⟨(a,r),rightCorner.2.1⟩
  have stepX : rotation.vertexRotation x = e := leftCorner.2.2
  have stepE : rotation.vertexRotation e = y := rightCorner.2.2
  have offX : x.symm.fst ∉ CycleFaceShores.rim p := by
    rw [rim]
    change l ∉ ({a,b,c} : Finset V)
    have first : l ≠ a := leftCorner.1.ne.symm
    have second : l ≠ b := (Corner.rotate rotation tri leftCorner).1.ne
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or]
      using And.intro first (And.intro second notLeft.symm)
  have offY : y.symm.fst ∉ CycleFaceShores.rim p := by
    rw [rim]
    change r ∉ ({a,b,c} : Finset V)
    have first : r ≠ a := rightCorner.2.1.ne.symm
    have second : r ≠ b := (Corner.rotate rotation tri rightCorner).1.ne.symm
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or]
      using And.intro first (And.intro second notRight.symm)
  have clique : G.IsClique (CycleFaceShores.rim p : Set V) := by
    rw [rim]
    intro u hu v hv different
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals
      first
      | exact (different rfl).elim
      | exact ab
      | exact bc
      | exact ca
      | exact ab.symm
      | exact bc.symm
      | exact ca.symm
  have small : (CycleFaceShores.rim p).card ≤ 3 := by rw [rim]; exact Finset.card_le_three
  obtain ⟨side,_,cuts,_,_⟩ := NativeSphericalCycleCut.exists_cut rotation sphere minimum p
    (cycle a b c ab bc ca)
  have yAbsent : y.edge ∉ p.edges := fun member =>
    offY (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges member))
  have atY := CycleFaceShores.off_edge rotation p side cuts y yAbsent
  have faceX : dartOrbitFace R x.symm = dartOrbitFace R e := by
    have same := dartOrbitFace_phi_eq R x.symm
    change dartOrbitFace R (rotation.vertexRotation x) = dartOrbitFace R x.symm at same
    rw [stepX] at same
    exact same.symm
  have faceE : dartOrbitFace R e.symm = dartOrbitFace R y := by
    have same := dartOrbitFace_phi_eq R e.symm
    change dartOrbitFace R (rotation.vertexRotation e) = dartOrbitFace R e.symm at same
    rw [stepE] at same
    exact same.symm
  have member : e.edge ∈ p.edges := by simp [e,p,triangle,SimpleGraph.Dart.edge]
  have different := (cuts e).mp member
  rw [← faceX,faceE] at different
  have split : Split G Finset.univ (CycleFaceShores.left rotation p side)
      (CycleFaceShores.right rotation p side) := by
    rcases different with forward | backward
    · exact CycleFaceShores.proper_split rotation sphere p side cuts clique small x.symm y.symm
        offX offY forward.1 (atY.not.mp forward.2)
    · exact CycleFaceShores.proper_split rotation sphere p side cuts clique small y.symm x.symm
        offY offX (atY.mp backward.1) backward.2
  exact ⟨_,_,split,(CycleFaceShores.intersection rotation sphere p side cuts).trans
    (rim a b c ab bc ca)⟩

end
end FourColor.FlankedTriangleSplit
