import MettapediaFourColor.LocalPortBarrierBudget

/-!
# A perfect matching outside each marked hexagon

A matching barrier would leave at most fourteen same-side darts after
putting x and y back on one side of the cut. The four edges ab, bc, cd,
yx already contribute four such darts on this face alone. Euler supplies
at least twelve other faces that each need one.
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

def OnSix (D : Data K) (x y : V) :=
  ∃ d : K.Dart, d.fst = x ∧ d.snd = y ∧
    ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6

structure Marked (D : Data K) (w : Fin 6 ↪ V) : Prop extends Hex K w where
  first : OnSix D (w 1) (w 2)
  middle : OnSix D (w 2) (w 3)
  last : OnSix D (w 3) (w 4)
  back : OnSix D (w 5) (w 0)

include sphere g in
theorem Marked.floor (h : Marked D w) (off : B ⊆ (patch K w)ᶜ) :
    16 ≤ (same K (ends w ∪ B)).card := by
  obtain ⟨p,a,b,hp⟩ := h.first
  obtain ⟨q,c,d,hq⟩ := h.middle
  obtain ⟨r,e,f,hr⟩ := h.last
  obtain ⟨s,j,k,hs⟩ := h.back
  apply surface_floor g sphere (ends w ∪ B) (A := {p,q,r,s})
  · have pq : p ≠ q := fun t => h.ab.ne (a.symm.trans (t ▸ c))
    have pr : p ≠ r := fun t => neq w (by decide : (1 : Fin 6) ≠ 3) (a.symm.trans (t ▸ e))
    have ps : p ≠ s := fun t => neq w (by decide : (1 : Fin 6) ≠ 5) (a.symm.trans (t ▸ j))
    have qr : q ≠ r := fun t => h.bc.ne (c.symm.trans (t ▸ e))
    have qs : q ≠ s := fun t => neq w (by decide : (2 : Fin 6) ≠ 5) (c.symm.trans (t ▸ j))
    have rs : r ≠ s := fun t => neq w (by decide : (3 : Fin 6) ≠ 5) (e.symm.trans (t ▸ j))
    simp [pq,pr,ps,qr,qs,rs]
  · have away (i : Fin 6) : w i ∉ B := fun t => Finset.mem_compl.mp (off t) (h.rim i)
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_same,
      a,b,c,d,e,f,j,k,Finset.mem_union,mem_ends,away,w.injective.eq_iff]
    decide
  · intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> assumption

include sphere g in
theorem Marked.matching (internal : CubicDualInternallySixConnected K) (h : Marked D w) :
    Covered K (patch K w) := by
  have n : Fintype.card K.Dart = 3 * Fintype.card V :=
    D.toRotationSystem.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have even : Even (Fintype.card V) := by
    have e := D.toRotationSystem.card_darts_eq_twice_card_edges
    change Fintype.card K.Dart = 2 * _ at e
    rw [Nat.even_iff]
    omega
  by_contra bad
  obtain ⟨B,off,bound⟩ := tutte_cut g internal even (h.eight g) (h.budget g) bad
  have low := h.floor g sphere off
  have total := same_count K (ends w ∪ B)
  rw [n,apart_add (h.shield.shrink (Finset.Subset.refl _) off),h.four g] at total
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
