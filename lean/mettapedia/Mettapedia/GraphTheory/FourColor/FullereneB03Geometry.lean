import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry

/-!
# Literal geometry of the longer branched replacement

The B₀,₃ rim has twenty-four vertices, five chords and fourteen ordered
ports. Its twelve-vertex path replacement has the same ordered face return
and Euler mass. In every connected retained exterior, replacing the rim
preserves the bridgeless spherical cubic class and removes twelve vertices.

The two shortened facial arcs are retained explicitly. Pentagon/hexagon
closure and universal colouring repair remain separate obligations.
The patch is the B family of Brinkmann, Goedgebeur and McKay,
The Generation of Fullerenes, arXiv:1207.7010v2, Figures 1 and 2.
-/

namespace Mettapedia.GraphTheory.FourColor.FullereneB03Geometry

open scoped Matrix
open GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24CompositeSeamCubic GoertzelV24TwoEdgeCutMinimality
open SerialTangleSmallCutTransfer OpenTangleMarkedFace OpenTanglePortReplacement
open OpenTangleReplacementEuler SerialTangleFaceTransfer SerialTangleFaceCode
open PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open FullereneL0Geometry

abbrev SmallI := Fin 11 × Bool
abbrev SmallD := SmallI ⊕ Fin 14
abbrev LargeI := Fin 29 × Bool
abbrev LargeD := LargeI ⊕ Fin 14

def smallStart (i : Fin 11) : Fin 12 := i.castSucc
def smallFinish (i : Fin 11) : Fin 12 := i.succ
def smallPort : Fin 14 → Fin 12 := ![0,2,3,5,7,9,11,11,10,8,6,4,1,0]
def smallVert : SmallD → Fin 12
  | .inl (e,b) => if b then smallFinish e else smallStart e
  | .inr p => smallPort p

def smallStar (s : Fin 12 × Fin 3) : SmallD :=
  ![![.inr 0,.inr 13,.inl (0,false)],![.inr 12,.inl (1,false),.inl (0,true)],![.inl (2,false),.inr 1,.inl (1,true)],![.inl (3,false),.inr 2,.inl (2,true)],![.inr 11,.inl (4,false),.inl (3,true)],![.inl (5,false),.inr 3,.inl (4,true)],![.inr 10,.inl (6,false),.inl (5,true)],![.inl (7,false),.inr 4,.inl (6,true)],![.inr 9,.inl (8,false),.inl (7,true)],![.inl (9,false),.inr 5,.inl (8,true)],![.inr 8,.inl (10,false),.inl (9,true)],![.inr 7,.inr 6,.inl (10,true)]] s.1 s.2

def smallSlot : SmallD → Fin 12 × Fin 3
  | .inl (e,false) => ![(0,2),(1,1),(2,0),(3,0),(4,1),(5,0),(6,1),(7,0),(8,1),(9,0),(10,1)] e
  | .inl (e,true) => ![(1,2),(2,2),(3,2),(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2)] e
  | .inr p => ![(0,0),(2,1),(3,1),(5,1),(7,1),(9,1),(11,1),(11,0),(10,0),(8,0),(6,0),(4,0),(1,0),(0,1)] p

def smallCoords : SmallD ≃ Fin 12 × Fin 3 where
  toFun := smallSlot
  invFun := smallStar
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def smallRotation : Equiv.Perm SmallD :=
  (smallCoords.trans (nextSlot (Fin 12))).trans smallCoords.symm

def small : OpenTangleData (Fin 12) SmallI (Fin 14) where
  interiorVert := fun d => smallVert (.inl d)
  boundaryVert := smallPort
  interiorAlpha := internalFlip 11
  interiorAlpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  interiorAlpha_fixfree := by
    rintro ⟨e,b⟩
    cases b <;> simp [internalFlip,FullereneL0ColourContract.flip]
  rho := smallRotation
  vert_rho := by decide +kernel
  interior_no_self_loops := by decide +kernel
  outer := .inr 0

def largeStart : Fin 29 → Fin 24 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,1,4,6,8,10]
def largeFinish : Fin 29 → Fin 24 := ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,0,21,20,18,16,14]
def largePort : Fin 14 → Fin 24 := ![0,2,3,5,7,9,11,12,13,15,17,19,22,23]
def largeVert : LargeD → Fin 24
  | .inl (e,b) => if b then largeFinish e else largeStart e
  | .inr p => largePort p

def largeStar (s : Fin 24 × Fin 3) : LargeD :=
  ![![.inl (23,true),.inl (0,false),.inr 0],![.inl (0,true),.inl (24,false),.inl (1,false)],![.inl (1,true),.inl (2,false),.inr 1],![.inl (2,true),.inl (3,false),.inr 2],![.inl (3,true),.inl (25,false),.inl (4,false)],![.inl (4,true),.inl (5,false),.inr 3],![.inl (5,true),.inl (26,false),.inl (6,false)],![.inl (6,true),.inl (7,false),.inr 4],![.inl (7,true),.inl (27,false),.inl (8,false)],![.inl (8,true),.inl (9,false),.inr 5],![.inl (9,true),.inl (28,false),.inl (10,false)],![.inl (10,true),.inl (11,false),.inr 6],![.inl (11,true),.inl (12,false),.inr 7],![.inl (12,true),.inl (13,false),.inr 8],![.inl (13,true),.inl (28,true),.inl (14,false)],![.inl (14,true),.inl (15,false),.inr 9],![.inl (15,true),.inl (27,true),.inl (16,false)],![.inl (16,true),.inl (17,false),.inr 10],![.inl (17,true),.inl (26,true),.inl (18,false)],![.inl (18,true),.inl (19,false),.inr 11],![.inl (19,true),.inl (25,true),.inl (20,false)],![.inl (20,true),.inl (24,true),.inl (21,false)],![.inl (21,true),.inl (22,false),.inr 12],![.inl (22,true),.inl (23,false),.inr 13]] s.1 s.2

def largeSlot : LargeD → Fin 24 × Fin 3
  | .inl (e,false) => ![(0,1),(1,2),(2,1),(3,1),(4,2),(5,1),(6,2),(7,1),(8,2),(9,1),(10,2),(11,1),(12,1),(13,1),(14,2),(15,1),(16,2),(17,1),(18,2),(19,1),(20,2),(21,2),(22,1),(23,1),(1,1),(4,1),(6,1),(8,1),(10,1)] e
  | .inl (e,true) => ![(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(0,0),(21,1),(20,1),(18,1),(16,1),(14,1)] e
  | .inr p => ![(0,2),(2,2),(3,2),(5,2),(7,2),(9,2),(11,2),(12,2),(13,2),(15,2),(17,2),(19,2),(22,2),(23,2)] p

def largeCoords : LargeD ≃ Fin 24 × Fin 3 where
  toFun := largeSlot
  invFun := largeStar
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def largeRotation : Equiv.Perm LargeD :=
  (largeCoords.trans (nextSlot (Fin 24))).trans largeCoords.symm

def large : OpenTangleData (Fin 24) LargeI (Fin 14) where
  interiorVert := fun d => largeVert (.inl d)
  boundaryVert := largePort
  interiorAlpha := internalFlip 29
  interiorAlpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  interiorAlpha_fixfree := by
    rintro ⟨e,b⟩
    cases b <;> simp [internalFlip,FullereneL0ColourContract.flip]
  rho := largeRotation
  vert_rho := by decide +kernel
  interior_no_self_loops := by decide +kernel
  outer := .inr 0

def smallArcLength : Fin 14 → Nat := ![1,3,2,3,3,3,3,1,2,3,3,3,4,2]
def largeArcLength : Fin 14 → Nat := ![2,3,2,3,3,3,3,2,2,3,3,3,4,2]

local instance boundaryDecidable {I : Type} (d : I ⊕ Fin 14) : Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

private theorem return_of_arc {V I : Type} [Fintype I] [DecidableEq I]
    (T : OpenTangleData V I (Fin 14)) (p : Fin 14)
    (h : ∃ n : Fin 5, 0 < n.val ∧
      ((openPhi T)^n.val) (.inr p) = .inr (p-1) ∧
      ∀ i : Fin 5, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi T)^i.val) (.inr p))) : returnCode T p = p-1 := by
  obtain ⟨n,hpos,hend,hbefore⟩ := h
  have arc : ReturnArc (openPhi T) Boundary (.inr p) (.inr (p-1)) n.val := by
    refine ⟨hpos,hend,?_⟩
    intro i hi hin
    exact hbefore ⟨i,by omega⟩ hi hin
  have hr := nextHit_eq_of_returnArc (openPhi T) Boundary
    ⟨.inr p,trivial⟩ ⟨.inr (p-1),trivial⟩ arc
  change boundaryCoordinate I (Fin 14)
    (nextHitPerm (openPhi T) Boundary ⟨.inr p,trivial⟩) = p-1
  rw [hr]
  rfl

theorem small_arc : ∀ p : Fin 14, ∃ n : Fin 5,
    n.val = smallArcLength p ∧ 0 < n.val ∧
    ((openPhi small)^n.val) (.inr p) = .inr (p-1) ∧
    ∀ i : Fin 5, 0 < i.val → i.val < n.val →
      ¬ Boundary (((openPhi small)^i.val) (.inr p)) := by
  decide +kernel

theorem small_return (p : Fin 14) : returnCode small p = p-1 := by
  obtain ⟨n,_,hn⟩ := small_arc p
  exact return_of_arc small p ⟨n,hn⟩

theorem large_arc : ∀ p : Fin 14, ∃ n : Fin 5,
    n.val = largeArcLength p ∧ 0 < n.val ∧
    ((openPhi large)^n.val) (.inr p) = .inr (p-1) ∧
    ∀ i : Fin 5, 0 < i.val → i.val < n.val →
      ¬ Boundary (((openPhi large)^i.val) (.inr p)) := by
  decide +kernel

theorem large_return (p : Fin 14) : returnCode large p = p-1 := by
  obtain ⟨n,_,hn⟩ := large_arc p
  exact return_of_arc large p ⟨n,hn⟩

theorem same_return : returnCode small = returnCode large := by
  ext p
  rw [small_return,large_return]

/-- Exactly two boundary sectors lose one edge in the inverse surgery. -/
theorem two_shortened_arcs (p : Fin 14) :
    largeArcLength p = smallArcLength p + if p = 0 ∨ p = 7 then 1 else 0 := by
  revert p
  decide +kernel

theorem small_faces : (openPhi small).partition.parts.card = 1 := by decide +kernel
theorem large_faces : (openPhi large).partition.parts.card = 7 := by decide +kernel

theorem same_mass : eulerMass small = eulerMass large := by
  simp only [eulerMass,small_faces,large_faces]
  decide

theorem small_cubic : OpenIsCubic small := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem small_cyclic : OpenRotationCyclic small := by
  have finite : ∀ d e : SmallD, small.vertOf d = small.vertOf e →
      ∃ n : Fin 3, (small.rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n,hn⟩ := finite d e hv
  exact ⟨(n.val : Int),by rw [zpow_natCast]; exact hn⟩

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem small_step (i : Fin 11) : (sideMultigraph small).Step i.castSucc i.succ := by
  refine ⟨sideEdgeOf small (i,false),by simp,?_⟩
  simpa [small,internalFlip,FullereneL0ColourContract.flip,smallVert,smallStart,smallFinish]
    using sideMultigraph_ends small (i,false)

theorem small_connected : (sideMultigraph small).Connected := by
  have from_zero : ∀ v : Fin 12, (sideMultigraph small).Reach 0 v := by
    intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i hi => exact hi.trans (.single (small_step i))
  intro u v
  exact (Multigraph.reach_symm (from_zero u)).trans (from_zero v)

theorem small_ports_surjective : Function.Surjective small.boundaryVert := by decide +kernel

variable {V I B : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]
  (outside : OpenTangleData V I B) (seam : B ≃ Fin 14)

/-- Every connected retained exterior supports the same literal strict
geometric reduction. This theorem does not assume a colouring repair. -/
theorem smaller_geometry
    (hout : (sideMultigraph outside).Connected)
    (hlarge : BridgelessSphericalCubicMapData
      (outside.composeRotationSystem large seam)) :
    BridgelessSphericalCubicMapData (outside.composeRotationSystem small seam) ∧
      Fintype.card (V ⊕ Fin 12) < Fintype.card (V ⊕ Fin 24) := by
  constructor
  · apply OpenTangleReplacementClass.mapClass outside large small seam
      same_return.symm same_mass.symm small_cubic small_cyclic hout small_connected
    · apply OpenTangleConnectedReplacement.essential_of_surjective
      intro v
      obtain ⟨p,hp⟩ := small_ports_surjective v
      exact ⟨seam.symm p,by simpa using hp⟩
    · exact seam.symm.injective.ne (by decide : (0 : Fin 14) ≠ 1)
    · exact hlarge
  · simp [Fintype.card_sum]

end
end Mettapedia.GraphTheory.FourColor.FullereneB03Geometry
