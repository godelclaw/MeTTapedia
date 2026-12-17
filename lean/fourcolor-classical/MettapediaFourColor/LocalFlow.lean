import MettapediaFourColor.LocalOpening
import MettapediaFourColor.MinimalSingletonContract

/-!
# The local form of a one-zero flow

The reference two-vertex reduction and a smaller-map colouring give
a conserved flow vanishing on just one edge. The two other colours
at each end coincide. Thus one of the three nonzero colours is
absent from both ends.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev Ink := Mettapedia.GraphTheory.FourColor.Color

variable {V : Type} {G : SimpleGraph V} {x y : V}

structure Single (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) : Prop where
  edge : G.Adj x y
  zero : ∀ i j, G.Adj i j → (f s(i,j) = 0 ↔ s(i,j) = s(x,y))
  sum : ∀ i a b c, G.Adj i a → G.Adj i b → G.Adj i c →
    a ≠ b → a ≠ c → b ≠ c → f s(i,a) + (f s(i,b) + f s(i,c)) = 0

theorem single_of_minimal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (data : Data G) (small : GraphBackedVertexMinimalTaitCounterexample data)
    (e : G.Adj x y) : ∃ f, Single G x y f := by
  let d : G.Dart := ⟨(x,y),e⟩
  obtain ⟨w,conserved,zeros⟩ := MinimalSingletonContract.one_zero data small d
  let f (z : Sym2 V) := if h : z ∈ G.edgeSet then w ⟨z,h⟩ else 0
  have lab (i j) (h : G.Adj i j) :
      f s(i,j) = w ⟨s(i,j),h⟩ := dite_eq_left (show s(i,j) ∈ G.edgeSet from h)
  refine ⟨f,e,fun i j h => ?_,?_⟩
  · rw [lab _ _ h,zeros]
    exact ⟨fun z => congrArg Subtype.val z,fun z => Subtype.ext z⟩
  intro i a b c ha hb hc ab ac bc
  let u : G.edgeSet := ⟨s(i,a),ha⟩
  let v : G.edgeSet := ⟨s(i,b),hb⟩
  let t : G.edgeSet := ⟨s(i,c),hc⟩
  have uv : u ≠ v := fun z => ab (by simpa [u,v,hb.ne] using congrArg Subtype.val z)
  have ut : u ≠ t := fun z => ac (by simpa [u,t,hc.ne] using congrArg Subtype.val z)
  have vt : v ≠ t := fun z => bc (by simpa [v,t,hc.ne] using congrArg Subtype.val z)
  have inc : data.toRotationSystem.incidentEdges i = incidentEdgeFinset G i := by
    ext z
    rw [GoertzelV24OrbitFaceCycleSpace.mem_toRotationSystem_incidentEdges_iff]
    simp [incidentEdgeFinset]
  have eq : incidentEdgeFinset G i = {u,v,t} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp [incidentEdgeFinset,u,v,t]
    · rw [incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic data small.spherical.cubic]
      simp [uv,ut,vt]
  have a0 := conserved i
  rw [inc,eq,Finset.sum_insert (by simp [uv,ut]),Finset.sum_pair vt] at a0
  rw [lab _ _ ha,lab _ _ hb,lab _ _ hc]
  exact a0

variable {f : Sym2 V → Ink}

theorem Single.swap (s : Single G x y f) : Single G y x f :=
  ⟨s.edge.symm,fun i j h => (s.zero i j h).trans (by rw [Sym2.eq_swap (a := y)]),s.sum⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem Single.ends (g : Geometry G) (s : Single G x y f) :
    ∃ a : Ink, ∀ j, G.Adj x j → f s(x,j) = 0 ∨ f s(x,j) = a := by
  obtain ⟨b,c,hb,hc,yb,yc,bc⟩ := arms g s.edge
  have z := (s.zero x y s.edge).mpr rfl
  have k := s.sum x y b c s.edge hb hc yb yc bc
  rw [z,zero_add] at k
  have eq : f s(x,b) = f s(x,c) :=
    (show ∀ u v : Ink, u + v = 0 → u = v by decide +kernel) _ _ k
  obtain ⟨d,dy,db,o⟩ := last_neighbor g s.edge hb yb
  have cd := ((o c).mp hc).resolve_left yc.symm
  have w := cd.resolve_right bc.symm
  subst d
  refine ⟨f s(x,b),fun j h => ?_⟩
  rcases (o j).mp h with rfl|rfl|rfl
  · exact .inl z
  · exact .inr eq.symm
  exact .inr rfl

theorem Single.missing (g : Geometry G) (s : Single G x y f) :
    ∃ a : Ink, a ≠ 0 ∧ ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i,j) ≠ a := by
  obtain ⟨u,h⟩ := s.ends g
  obtain ⟨v,k⟩ := s.swap.ends g
  obtain ⟨a,z,l,r⟩ :=
    (show ∀ u v : Ink, ∃ a : Ink, a ≠ 0 ∧ u ≠ a ∧ v ≠ a by decide +kernel) u v
  refine ⟨a,z,?_⟩
  rintro i (rfl|rfl) j e t
  · exact (h j e).elim (fun b => z (t.symm.trans b)) (fun b => l (b.symm.trans t))
  exact (k j e).elim (fun b => z (t.symm.trans b)) (fun b => r (b.symm.trans t))

end
end FourColor.Augment.Local
