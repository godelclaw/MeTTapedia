import MettapediaFourColor.LocalPortBarrierWedges

/-!
# Selecting the exterior from the embedded graph

Use any hexagon if present. In the absence of hexagons use any
pair of neighbouring pentagons. No starting colouring is required.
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
variable {v : Fin 8 ↪ V} {u : Fin 6 ↪ V}

include sphere g in
theorem Hex.select (internal : CubicDualInternallySixConnected K) (size : 20 ≤ Fintype.card V)
    (h : Hex K w) : ∃ u, Figure K w index6 u net6 ∧ usable K (rimSet w) u := by
  obtain ⟨u,f,width⟩ := h.shape g internal size
  refine ⟨u,f,f.tips.route g sphere internal width ?_⟩
  intro i
  obtain ⟨A,sub,away,eq⟩ := f.charge g i (avoid6 i) (cut6 i).1
  exact ⟨A,sub,away,.inl ⟨rim_card w,(cut6 i).2.trans_eq eq.symm⟩⟩

def NoSix (D : Data K) := ∀ f, ShortFaces.size D.toRotationSystem f ≠ 6

include sphere g in
theorem Joined.select (internal : CubicDualInternallySixConnected K)
    (size : 20 ≤ Fintype.card V) (none : NoSix D)
    (h : Joined K (around D) v) : ∃ u, Figure K v index8 u net8 ∧ usable K (rimSet v) u := by
  obtain ⟨u,f,width⟩ := h.shape g internal size
  refine ⟨u,f,f.tips.route g sphere internal width ?_⟩
  intro i
  obtain ⟨A,sub,away,eq⟩ := f.charge g i (avoid8 i) (cut8 i).1
  refine ⟨A,sub,away,.inr ⟨rim_card v,(cut8 i).2.trans_eq eq.symm,?_⟩⟩
  by_cases long : ∃ t, 6 < ShortFaces.size D.toRotationSystem t
  · exact .inl (thirteen g sphere long)
  right
  have pq (t) : ShortFaces.size D.toRotationSystem t = 5 := by
    have := none t
    have := Contact.girth D sphere g t
    have := not_exists.mp long t
    omega
  obtain ⟨a,b⟩ := octagon_edges g sphere pq h f.tips
  have hit {j : Fin 6} (ne : j ≠ i) : u j ∈ (rimSet u).erase (u i) :=
    Finset.mem_erase.mpr ⟨u.injective.ne ne,on_rim u j⟩
  by_cases ok : 0 ≠ i ∧ 3 ≠ i
  · exact ⟨_,hit ok.1,_,hit ok.2,a⟩
  exact ⟨_,hit (by omega : 5 ≠ i),_,hit (by omega : 2 ≠ i),b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
