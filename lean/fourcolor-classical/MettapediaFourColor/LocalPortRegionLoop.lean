import MettapediaFourColor.LocalPortRegionEntries

/-!
# The boundary of one complementary circuit

A perfect matching leaves disjoint circuits. Integrate the indicator of
one of them on the sphere. Its boundary test is missed by precisely the
perfect matchings that keep all the original spokes at that circuit.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {d : K.Dart} {q : Face D → Ink} {N : SimpleGraph V}

/-- The chosen face labels jump on just the circuit of x off M. -/
def Loop (D : Data K) (M : SimpleGraph V) (x : V) (p : Face D → Ink) :=
  ∀ d : K.Dart, p (left D d) + p (outer D d) = Cap.wall K M x s(d.fst,d.snd)

include sphere g in
theorem loop_exists (m : Local.Full K M) (x : V) : ∃ p, Loop D M x p :=
  FaceCut.integrate D sphere g (Cap.wall_circuit g m x).closed

theorem Loop.agree (b : Loop D M x p) (d : K.Dart) :
    p (left D d) = p (outer D d) ↔
      ((K \ M).Reachable x d.fst → M.Adj d.fst d.snd) := by
  rw [← ink_zero,b d,Cap.wall_val d.adj]
  by_cases a : (K \ M).Reachable x d.fst
  · rw [ite_eq_left a,inkOff]
    change (if M.Adj d.fst d.snd then (0 : Ink) else (0,1)) = 0 ↔ _
    by_cases h : M.Adj d.fst d.snd <;> simp [h,a,Prod.ext_iff]
  simp [a]

theorem Loop.flat (b : Loop D M x p) : Flat D M p :=
  fun d e => (b.agree d).mpr fun _ => e

/-- Keeping the whole test is a joint condition on a set of edges. -/
def KeepsSpokes (K M N : SimpleGraph V) (x : V) :=
  ∀ ⦃i j⦄, (K \ M).Reachable x i → M.Adj i j → N.Adj i j

theorem Loop.iff_spokes (b : Loop D M x p) (m : Local.Full K M) (n : Local.Full K N) :
    Flat D N p ↔ KeepsSpokes K M N x := by
  constructor
  · intro s i j r e
    obtain ⟨k,a⟩ := n.hit i
    let d : K.Dart := ⟨(i,k),n.sub a⟩
    have eq : M.Adj i k := (b.agree d).mp (s d a) r
    exact m.unique eq e ▸ a
  intro u d e
  apply (b.agree d).mpr
  intro r
  obtain ⟨j,a⟩ := m.hit d.fst
  exact n.unique (u r a) e ▸ a

include sphere g in
theorem Loop.load (b : Loop D M x p) (m : Local.Full K M) (i : V) :
    loadAt D M p i = if (K \ M).Reachable x i then (0,1) else 0 := by
  obtain ⟨j,r⟩ := m.hit i
  obtain ⟨k,_,ik,_,jk,_,_⟩ := arms g (m.sub r)
  have w : ¬ M.Adj i k := fun z => jk (m.unique r z)
  have eq : Cap.side D p i k + Cap.side D p k i = Cap.wall K M x s(i,k) := by
    rw [Cap.side_val D p ik,Cap.side_val D p ik.symm]
    exact b ⟨(i,k),ik⟩
  rw [jump sphere g m b.flat (show (K \ M).Adj i k from ⟨ik,w⟩),eq,Cap.wall_val ik]
  simp [inkOff,w]

include sphere g in
theorem at_mark (t : Partner K M H i j) (s : Flat D M p) :
    (∑ f ∈ oddFaces D, p f) = loadAt D M p i + loadAt D M p j := by
  rw [poles sphere g t s,corner_sum sphere g t.first s t.mark.1,
    corner_sum sphere g t.first s t.mark.1.symm,s.same t.edge t.mark.1,
    add_add_add_comm,ink_twice,zero_add]

include sphere g in
theorem Loop.demand (b : Loop D M x p) (t : Partner K M H x y)
    (apart : ¬ (K \ M).Reachable x y) : Demand D p := by
  unfold Demand
  rw [at_mark sphere g t b.flat,b.load sphere g t.first x,b.load sphere g t.first y,
    ite_eq_left Reachable.rfl,ite_eq_right apart,add_zero]
  decide


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
