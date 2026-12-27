import MettapediaFourColor.ShortBoundaryTrace

/-!
# Peeling a face from the binary boundary
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

open SimpleCycleSupport

abbrev span (G : SimpleGraph V) (a b c : V) := arc G a b + arc G b c + arc G c a

def Bend (G : SimpleGraph V) (h : G.edgeSet → F2) : Prop :=
  ∃ a b c, s(a, b) ∈ trace h ∧ s(b, c) ∈ trace h ∧ G.Adj c a

theorem peel {h : G.edgeSet → F2} {a b c : V}
    (x : s(a, b) ∈ trace h) (y : s(b, c) ∈ trace h) (z : G.Adj c a) :
    (trace (h + span G a b c)).card < (trace h).card := by
  let t := trace h
  have ab := (valid x).ne
  have bc := (valid y).ne
  have ne : s(a, b) ≠ s(b, c) := by rw [Sym2.eq_swap]; exact distinct z.ne.symm
  have xy : s(a, b) ≠ s(c, a) := by
    rw [show s(c, a) = s(a, c) from Sym2.eq_swap]
    exact distinct bc
  have yz : s(b, c) ≠ s(c, a) := by rw [Sym2.eq_swap]; exact distinct ab.symm
  have sub : trace (h + span G a b c) ⊆ insert s(c, a) ((t.erase s(a, b)).erase s(b, c)) := by
    intro w hw
    obtain ⟨e,rfl,active⟩ := exists_on hw
    simp only [Pi.add_apply,span,arc] at active
    by_cases q : e.val = s(c, a)
    · exact Finset.mem_insert.mpr (.inl q)
    by_cases r : e.val = s(a, b)
    · have value := binary (h e) ((on_edge _ e).mp (r.symm ▸ x))
      simp [value,r,ne,xy,show (1 : F2) + 1 = 0 by decide] at active
    by_cases s : e.val = s(b, c)
    · have value := binary (h e) ((on_edge _ e).mp (s.symm ▸ y))
      simp [value,s,ne.symm,yz,show (1 : F2) + 1 = 0 by decide] at active
    simp only [ite_eq_right q,ite_eq_right r,ite_eq_right s,add_zero] at active
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr
      ⟨s,Finset.mem_erase.mpr ⟨r,(on_edge h _).mpr active⟩⟩))
  have card := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have cut : s(b, c) ∈ t.erase s(a, b) := Finset.mem_erase.mpr ⟨ne.symm,y⟩
  have pos := Finset.card_pos.mpr ⟨_,cut⟩
  rw [Finset.card_erase_of_mem cut,Finset.card_erase_of_mem x] at card
  rw [Finset.card_erase_of_mem x] at pos
  omega

include sphere in
theorem peel_filled (core : Core G) {h : G.edgeSet → F2} (bend : Bend G h)
    (cycle : h ∈ f2CycleSpace G) :
    ∃ t, t ∈ f2CycleSpace G ∧ (trace t).card < (trace h).card ∧
      ∀ n, Filled rotation t n → Filled rotation h (n+1) := by
  obtain ⟨a,b,c,x,y,z⟩ := bend
  have unit := triangle rotation sphere core (valid x) (valid y) z
  refine ⟨h + span G a b c, ?_, peel x y z, ?_⟩
  · obtain ⟨p,_,val,_⟩ := unit
    exact (f2CycleSpace G).add_mem cycle
      (range_orbitFaceBoundaryLinearMap_le_f2CycleSpace rotation (two rotation sphere) ⟨p,val⟩)
  intro n fill
  have h' := fill.add rotation unit
  change Filled rotation (h + span G a b c + span G a b c) (n+1) at h'
  rwa [add_assoc,double,add_zero] at h'

end
end FourColor.ShortBoundary
