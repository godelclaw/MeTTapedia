import MettapediaFourColor.LocalPortBarrierFilling
import MettapediaFourColor.LocalPortBarrierOctagon
import MettapediaFourColor.LocalPortBarrierFrame

/-!
# Two alternations on each boundary

Number from the first end of the contact. Six consecutive sides of
a hexagon, or the eight outer sides of two pentagons, give the two
pairings. In the latter case the two central vertices are opposite.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

abbrev even6 : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
abbrev odd6 : Fin 6 → Fin 6 := ![5,2,1,4,3,0]
abbrev even8 : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]
abbrev odd8 : Fin 8 → Fin 8 := ![7,2,1,4,3,6,5,0]

structure BoundaryPair {n : ℕ} (K : SimpleGraph V) (u : Fin n ↪ V)
    (s t : Fin n → Fin n) : Prop where
  left : Scheme K u s
  right : Scheme K u t
  distinct : ∀ i, s i ≠ t i

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Hex.boundary (p : Hex K w) : BoundaryPair K w even6 odd6 := by
  refine ⟨⟨by unfold Function.Involutive; decide,?_⟩,
    ⟨by unfold Function.Involutive; decide,?_⟩,by decide⟩
  · intro i
    fin_cases i
    · exact p.xa
    · exact p.xa.symm
    · exact p.bc
    · exact p.bc.symm
    · exact p.dy
    exact p.dy.symm
  intro i
  fin_cases i
  · exact p.yx.symm
  · exact p.ab
  · exact p.ab.symm
  · exact p.cd
  · exact p.cd.symm
  exact p.yx

include sphere g in
theorem Marked.bare (internal : CubicDualInternallySixConnected K) (h : Marked D w) :
    Covered K (rimSet w) := by
  obtain ⟨m,a,b,len⟩ := h.back
  have p := h.toHex.boundary
  have ring := p.left.ring p.right p.distinct
  have c := ring.bound g (Finset.empty_subset _)
    ⟨by simp,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  rw [rim_card,Finset.card_empty,Nat.sub_zero] at c
  exact rim_six g sphere internal (rim_card w) c m (a.symm ▸ on_rim w 5)
    (b.symm ▸ on_rim w 0) len

variable {v : Fin 8 ↪ V} {R : V → V → V}

structure Joined (K : SimpleGraph V) (R : V → V → V) (v : Fin 8 ↪ V) : Prop where
  top : Local.Rim K R (v 0) (v 1) (v 2) (v 3) (v 4)
  bottom : Local.Rim K R (v 4) (v 5) (v 6) (v 7) (v 0)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Joined.boundary (p : Joined K R v) : BoundaryPair K v even8 odd8 := by
  refine ⟨⟨by unfold Function.Involutive; decide,?_⟩,
    ⟨by unfold Function.Involutive; decide,?_⟩,by decide⟩
  · intro i
    fin_cases i
    · exact p.top.ij
    · exact p.top.ij.symm
    · exact p.top.kl
    · exact p.top.kl.symm
    · exact p.bottom.ij
    · exact p.bottom.ij.symm
    · exact p.bottom.kl
    exact p.bottom.kl.symm
  intro i
  fin_cases i
  · exact p.bottom.lm.symm
  · exact p.top.jk
  · exact p.top.jk.symm
  · exact p.top.lm
  · exact p.top.lm.symm
  · exact p.bottom.jk
  · exact p.bottom.jk.symm
  exact p.bottom.lm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
