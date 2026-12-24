import MettapediaFourColor.LocalPortRegionSectors

/-!
# Counting the two sides of the exterior separately

Split the vertices outside a circuit according to any predicate
constant along exterior edges. Both sets send all their exits to
the circuit. Every nonempty set contains a whole complementary circuit.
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
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

def group (S P : V → Prop) (i : V) := ¬ S i ∧ P i

def ConstantOutside (K : SimpleGraph V) (S P : V → Prop) : Prop :=
  ∀ ⦃i j⦄, ¬ S i → ¬ S j → K.Adj i j → (P i ↔ P j)

variable {P : V → Prop}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem ConstantOutside.neg (a : ConstantOutside K S P) :
    ConstantOutside K S (fun v => ¬ P v) :=
  fun _ _ i j e => not_congr (a i j e)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem ConstantOutside.closed (a : ConstantOutside K S P)
    (h : Isolated K F x y S) (l : group S P i) (e : (K \ F).Adj i j) :
    group S P j :=
  have n := h.rev.closed l.1 e
  ⟨n,(a l.1 n e.1).mp l.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
def ConstantOutside.embed (a : ConstantOutside K S P)
    (e : CrossingSideDart K (group S P)) : CrossingSideDart K (fun v => ¬ S v) :=
  ⟨e.1,e.2.1.1,fun t => e.2.2 ⟨t,(a e.2.1.1 t e.1.adj).mp e.2.1.2⟩⟩

theorem ConstantOutside.sum (a : ConstantOutside K S P) :
    width K (group S P) + width K (group S fun v => ¬ P v) ≤ width K S := by
  let f := Sum.elim a.embed a.neg.embed
  have inj : Function.Injective f := by
    rintro (e|e) (d|d) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg
        (fun z : CrossingSideDart K (fun v => ¬ S v) => z.val) h))
    · have eq : e.val = d.val := congrArg Subtype.val h
      exact (d.2.1.2 (eq ▸ e.2.1.2)).elim
    · have eq : d.val = e.val := congrArg Subtype.val h.symm
      exact (e.2.1.2 (eq ▸ d.2.1.2)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg
        (fun z : CrossingSideDart K (fun v => ¬ S v) => z.val) h))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sum] at b
  exact b.trans_eq (width_compl K S)

include g in
theorem ConstantOutside.five (a : ConstantOutside K S P)
    (internal : CubicDualInternallySixConnected K) (h : Isolated K F x y S)
    (z : group S P i) (size : 3 ≤ (side S).card) : 5 ≤ width K (group S P) := by
  have c := Belt.cycle g h.full z fun _ _ p e => a.closed h p e
  apply CyclicFiveBoundary.five_le_crossing_card (G := K)
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v))
    internal.1 _ c
  rw [← size_side]
  refine size.trans (Finset.card_le_card ?_)
  intro v e
  exact mem_side.mpr (fun b => b.1 (mem_side.mp e))

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
