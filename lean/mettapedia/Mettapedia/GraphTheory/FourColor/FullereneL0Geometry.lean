import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract
import Mettapedia.GraphTheory.FourColor.OpenTangleReplacementClass
import Mettapedia.GraphTheory.FourColor.OpenTangleClosedWitness

/-! # Literal geometry of the six-port L₀ construction

Complete cubic stars determine the cyclic order of both pieces. Their
ordered boundary returns and Euler contributions agree although the
expansion adds four vertices and two pentagonal faces. These geometric
facts are independent of the colouring contract.
-/

namespace Mettapedia.GraphTheory.FourColor.FullereneL0Geometry

open FullereneL0ColourContract
open GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24CompositeSeamCubic GoertzelV24TwoEdgeCutMinimality
open SerialTangleSmallCutTransfer OpenTangleMarkedFace OpenTanglePortReplacement
open OpenTangleReplacementEuler SerialTangleFaceTransfer SerialTangleFaceCode
open PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open Fin.NatCast

local instance boundaryDecidable {I : Type} (d : I ⊕ Fin 6) : Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

def internalFlip (n : Nat) : Equiv.Perm (Fin n × Bool) where
  toFun := flip
  invFun := flip
  left_inv := by rintro ⟨e,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e,b⟩; cases b <;> rfl

def nextSlot (V : Type) : Equiv.Perm (V × Fin 3) where
  toFun := fun s => (s.1,s.2+1)
  invFun := fun s => (s.1,s.2-1)
  left_inv := by intro s; simp
  right_inv := by intro s; simp

def oldRotation : Equiv.Perm OldD :=
  (oldCoords.trans (nextSlot (Fin 4))).trans oldCoords.symm

def newRotation : Equiv.Perm NewD :=
  (newCoords.trans (nextSlot (Fin 8))).trans newCoords.symm

def tree : OpenTangleData (Fin 4) OldI (Fin 6) where
  interiorVert := fun d => oldVert (.inl d)
  boundaryVert := fun p => oldVert (.inr p)
  interiorAlpha := internalFlip 3
  interiorAlpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  interiorAlpha_fixfree := old.alpha_fixfree
  rho := oldRotation
  vert_rho := by decide +kernel
  interior_no_self_loops := old.no_self_loops
  outer := .inr 0

def pentagons : OpenTangleData (Fin 8) NewI (Fin 6) where
  interiorVert := fun d => newVert (.inl d)
  boundaryVert := fun p => newVert (.inr p)
  interiorAlpha := internalFlip 9
  interiorAlpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  interiorAlpha_fixfree := expanded.alpha_fixfree
  rho := newRotation
  vert_rho := by decide +kernel
  interior_no_self_loops := expanded.no_self_loops
  outer := .inr 0

private theorem port_eq {V I P : Type} (T U : PortTangle V I P)
    (hv : T.vert = U.vert) (ha : T.alpha = U.alpha) : T = U := by
  cases T
  cases U
  cases hv
  cases ha
  rfl

theorem tree_reduct : ofOpenTangleData tree = old := by
  apply port_eq
  · funext d
    cases d <;> rfl
  · rfl

theorem pentagons_reduct : ofOpenTangleData pentagons = expanded := by
  apply port_eq
  · funext d
    cases d <;> rfl
  · rfl

theorem tree_cubic : OpenIsCubic tree := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem pentagons_cubic : OpenIsCubic pentagons := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem tree_cyclic : OpenRotationCyclic tree := by
  have finite : ∀ d e : OldD, tree.vertOf d = tree.vertOf e →
      ∃ n : Fin 3, (tree.rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n,hn⟩ := finite d e hv
  exact ⟨(n.val : Int),by rw [zpow_natCast]; exact hn⟩

theorem pentagons_cyclic : OpenRotationCyclic pentagons := by
  have finite : ∀ d e : NewD, pentagons.vertOf d = pentagons.vertOf e →
      ∃ n : Fin 3, (pentagons.rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n,hn⟩ := finite d e hv
  exact ⟨(n.val : Int),by rw [zpow_natCast]; exact hn⟩

private theorem return_of_arc {V I : Type} [Fintype I] [DecidableEq I]
    (T : OpenTangleData V I (Fin 6)) (p : Fin 6)
    (h : ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi T)^n.val) (.inr p) = .inr (p+1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi T)^i.val) (.inr p))) : returnCode T p = p+1 := by
  obtain ⟨n,hpos,hend,hbefore⟩ := h
  have arc : ReturnArc (openPhi T) Boundary (.inr p) (.inr (p+1)) n.val := by
    refine ⟨hpos,hend,?_⟩
    intro i hi hin
    exact hbefore ⟨i,by omega⟩ hi hin
  have hr := nextHit_eq_of_returnArc (openPhi T) Boundary
    ⟨.inr p,trivial⟩ ⟨.inr (p+1),trivial⟩ arc
  change boundaryCoordinate I (Fin 6)
    (nextHitPerm (openPhi T) Boundary ⟨.inr p,trivial⟩) = p+1
  rw [hr]
  rfl

theorem tree_return (p : Fin 6) : returnCode tree p = p+1 := by
  have finite : ∀ p : Fin 6, ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi tree)^n.val) (.inr p) = .inr (p+1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi tree)^i.val) (.inr p)) := by decide +kernel
  exact return_of_arc tree p (finite p)

theorem pentagons_return (p : Fin 6) : returnCode pentagons p = p+1 := by
  have finite : ∀ p : Fin 6, ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi pentagons)^n.val) (.inr p) = .inr (p+1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi pentagons)^i.val) (.inr p)) := by decide +kernel
  exact return_of_arc pentagons p (finite p)

theorem same_return : returnCode tree = returnCode pentagons := by
  ext p
  rw [tree_return,pentagons_return]

theorem tree_faces : (openPhi tree).partition.parts.card = 1 := by decide +kernel
theorem pentagons_faces : (openPhi pentagons).partition.parts.card = 3 := by decide +kernel

theorem same_mass : eulerMass tree = eulerMass pentagons := by
  simp only [eulerMass,tree_faces,pentagons_faces]
  decide

theorem four_more_vertices : Fintype.card (Fin 8) = Fintype.card (Fin 4)+4 := by decide

theorem joint_open_colour (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    OpenTangleClosedWitness.IsColor pentagons
      (newField (jointWord a b) (jointNewEdges a b)).color := by
  have h := (new_proper_iff _ _).mpr (joint_new_proper a b ha hb hab)
  have vertex : ∀ d, pentagons.vertOf d = expanded.vert d := by
    intro d
    cases d <;> rfl
  refine ⟨fun _ => rfl,?_,h.1⟩
  intro d e hv hne
  rw [vertex,vertex] at hv
  exact h.2 d e hv hne

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem tree_step (i : Fin 3) : (sideMultigraph tree).Step i.castSucc i.succ := by
  refine ⟨sideEdgeOf tree (i,false),by simp,?_⟩
  simpa [tree,internalFlip,FullereneL0ColourContract.flip,oldVert]
    using sideMultigraph_ends tree (i,false)

theorem tree_connected : (sideMultigraph tree).Connected := by
  have from_zero : ∀ v : Fin 4, (sideMultigraph tree).Reach 0 v := by
    intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i hi => exact hi.trans (.single (tree_step i))
  intro u v
  exact (Multigraph.reach_symm (from_zero u)).trans (from_zero v)

theorem tree_ports_surjective : Function.Surjective tree.boundaryVert := by decide +kernel

variable {V I B : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]
  (outside : OpenTangleData V I B) (seam : B ≃ Fin 6)

/-- The whole exterior field is retained, including every matched attachment. -/
theorem joint_reconstruction (l : I ⊕ B → Color)
    (hl : OpenTangleClosedWitness.IsColor outside l)
    (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (joint : ∀ p, l (.inr (seam.symm p)) = jointWord a b p) :
    ∃ c : (outside.composeRotationSystem pentagons seam).EdgeColoring Color,
      (outside.composeRotationSystem pentagons seam).IsTaitEdgeColoring c ∧
      ∀ d, c ((outside.composeRotationSystem pentagons seam).edgeOf
        (composeDartEquiv (.inl d))) = l d := by
  have agree : ∀ p, l (.inr p) =
      (newField (jointWord a b) (jointNewEdges a b)).color (.inr (seam p)) := by
    intro p
    simpa [newField] using joint (seam p)
  exact OpenTangleClosedWitness.glueOpen outside pentagons seam l
    (newField (jointWord a b) (jointNewEdges a b)).color hl
    (joint_open_colour a b ha hb hab) agree

/-- A genuine colouring of the literal smaller map supplies the retained
exterior. The joint seam guard remains explicit; it is not geometric supply. -/
theorem reconstruct_smaller_colouring
    (c : (outside.composeRotationSystem tree seam).EdgeColoring Color)
    (hc : (outside.composeRotationSystem tree seam).IsTaitEdgeColoring c)
    (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (joint : ∀ p, c ((outside.composeRotationSystem tree seam).edgeOf
      (composeDartEquiv (.inl (.inr (seam.symm p))))) = jointWord a b p) :
    ∃ full : (outside.composeRotationSystem pentagons seam).EdgeColoring Color,
      (outside.composeRotationSystem pentagons seam).IsTaitEdgeColoring full ∧
      ∀ d, full ((outside.composeRotationSystem pentagons seam).edgeOf
        (composeDartEquiv (.inl d))) =
        c ((outside.composeRotationSystem tree seam).edgeOf (composeDartEquiv (.inl d))) := by
  obtain ⟨l,r,hl,_hr,_hm,readback⟩ :=
    OpenTangleClosedWitness.restrictOpen outside tree seam c hc
  have shared : ∀ p, l (.inr (seam.symm p)) = jointWord a b p := by
    intro p
    rw [readback]
    exact joint p
  obtain ⟨full,hfull,hret⟩ := joint_reconstruction outside seam l hl a b ha hb hab shared
  exact ⟨full,hfull,fun d => (hret d).trans (readback d)⟩

/-- The inverse is a literal smaller map in the same induction class. Its
universal colouring reconstruction is a separate, unsatisfied obligation. -/
theorem smaller_geometry
    (hout : (sideMultigraph outside).Connected)
    (hlarge : BridgelessSphericalCubicMapData
      (outside.composeRotationSystem pentagons seam)) :
    BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam) ∧
      Fintype.card (V ⊕ Fin 4) < Fintype.card (V ⊕ Fin 8) := by
  constructor
  · apply OpenTangleReplacementClass.mapClass outside pentagons tree seam
      same_return.symm same_mass.symm tree_cubic tree_cyclic hout tree_connected
    · apply OpenTangleConnectedReplacement.essential_of_surjective
      intro v
      obtain ⟨p,hp⟩ := tree_ports_surjective v
      exact ⟨seam.symm p,by simpa using hp⟩
    · exact seam.symm.injective.ne (by decide : (0 : Fin 6) ≠ 1)
    · exact hlarge
  · simp [Fintype.card_sum]

end
end Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
