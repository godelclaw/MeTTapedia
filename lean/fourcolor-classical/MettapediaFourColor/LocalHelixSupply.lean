import MettapediaFourColor.LocalHelixSpine
import MettapediaFourColor.LocalGeometric

/-! # From the face coordinates of a cubic map to a strict gain

The chart records a face coordinate on each dart. It must agree
around every face and map each pair across an edge to adjacent
positions. It contains neither colour nor matching choices. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option synthInstance.maxSize 2048

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {R : V → V → V}

structure Chart (G : SimpleGraph V) (R : V → V → V) (H : SimpleGraph W) where
  loc : V → V → W
  trace : ∀ ⦃x y⦄, G.Adj x y → loc x (R x y) = loc y x
  across : ∀ ⦃x y⦄, G.Adj x y → H.Adj (loc x y) (loc y x)

def ink (c : Colour) : Ink := ![(0,0),(0,1),(1,0),(1,1)] c

theorem ink_inj : Function.Injective ink :=
  show ∀ ⦃i j⦄, ink i = ink j → i = j by decide +kernel

variable [Fintype V] [DecidableRel G.Adj]

theorem cut_conserved (g : Geometry G) (r : Rho G R) (f : V → V → Ink)
    (trace : ∀ ⦃x y⦄, G.Adj x y → f x (R x y) = f y x) :
    Boundary G (Clock.diff f) 0 := by
  intro x a b c e p h ab ac bc
  have one (u v w : V) (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (eq : R x u = v) :
      Clock.diff f s(x,u) + (Clock.diff f s(x,v) + Clock.diff f s(x,w)) = 0 := by
    obtain ⟨y,z⟩ := r.cycle hu hv hw uv uw vw eq
    rw [Clock.delta,Clock.delta,Clock.delta,← trace hu,← trace hv,← trace hw,eq,y,z]
    exact (show ∀ x y z : Ink, x+y+(y+z+(z+x)) = 0 by decide +kernel) _ _ _
  rcases eq_or_ne (R x a) b with t|t
  · exact one _ _ _ e p h ab ac bc t
  have u := ((list_three g e p h ab ac bc _ (r.near e)).resolve_left (r.away e)).resolve_left t
  rw [add_comm (Clock.diff f s(x,b))]
  exact one _ _ _ e h p ac ab bc.symm u

theorem Chart.colour (c : Chart G R H) (g : Geometry G) (r : Rho G R)
    (h : H.Colorable 4) : TaitColorable G := by
  classical
  obtain ⟨p⟩ := h
  let f i j := ink (p (c.loc i j))
  have b := cut_conserved g r f (fun _ _ a => congrArg (fun w => ink (p w)) (c.trace a))
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.incidentDegree i))).mpr
  refine ⟨_,graph_boundary g b,?_⟩
  rintro ⟨⟨i,j⟩,e⟩ u
  exact p.valid (c.across e) (ink_inj ((ink_zero (f i j) (f j i)).mp u))

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem gain (g : Geometry G) {p : V → F2} {X : Finset V} (a : Narrow G p X)
    (L : Arm → Stair n d) (hd : 2 ≤ d) (c : Chart G (around D) (graph L)) :
    ∃ q, Better G p q :=
  gain_of_tait g a (c.colour g (around_rho D sphere g) (coloured L hd))

end

end FourColor.Augment.Local.Helix
