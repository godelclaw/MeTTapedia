import MettapediaFourColor.LocalPortRegionRimCut

/-!
# Counting the exits from a union of complementary circuits

Every vertex has at most one edge leaving such a union. A side of
size at most five separating the ends of the mark has size exactly five.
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

def Thin (K : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ ⦃v a b⦄, S v → K.Adj v a → K.Adj v b → ¬ S a → ¬ S b → a = b

omit [DecidableEq V] in
theorem Thin.count {T : Finset V} (h : Thin K S)
    (key : ∀ ⦃i j⦄, S i → K.Adj i j → ¬ S j → i ∈ T) : width K S ≤ T.card := by
  let f : CrossingSideDart K S → T := fun e => ⟨e.1.fst,key e.2.1 e.1.adj e.2.2⟩
  have inj : Function.Injective f := by
    intro a b eq
    have first : a.1.fst = b.1.fst := congrArg Subtype.val eq
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext first (h a.2.1 a.1.adj (first.symm ▸ b.1.adj) a.2.2 b.2.2)
  simpa [width] using Fintype.card_le_of_injective f inj

structure Isolated (K H : SimpleGraph V) (x y : V) (S : V → Prop) : Prop where
  inside : S x
  outside : ¬ S y
  full : Local.Full K H
  closed : ∀ ⦃i j⦄, S i → (K \ H).Adj i j → S j

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Isolated.takes (h : Isolated K H x y S) (a : S i) (e : K.Adj i j) (b : ¬ S j) :
    H.Adj i j := Classical.byContradiction fun c => b (h.closed a ⟨e,c⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Isolated.thin (h : Isolated K H x y S) : Thin K S :=
  fun _ _ _ a u v b c => h.full.unique (h.takes a u b) (h.takes a v c)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Isolated.rev (h : Isolated K H x y S) : Isolated K H y x (fun v => ¬ S v) :=
  ⟨h.outside,not_not.mpr h.inside,h.full,fun _ _ a e b => a (h.closed b e.symm)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Common.isolates (h : Common K F x y S) (t : Partner K F H x y) :
    Isolated K H x y S := ⟨h.inside,h.outside,t.second,fun _ _ => h.closed t⟩

include g in
theorem Isolated.five (h : Isolated K H x y S)
    (internal : CubicDualInternallySixConnected K) (small : (side S).card ≤ 5) :
    (side S).card = 5 := by
  have a := Belt.cycle g h.full h.inside fun _ _ a b => h.closed a b
  have l := sum_sides S
  have n := g.large
  have lo : 5 ≤ width K S := CyclicFiveBoundary.five_le_crossing_card (G := K)
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v))
    internal.1 S a (by rw [← size_side]; omega)
  have hi := h.thin.count (T := side S) (fun _ _ s _ _ => mem_side.mpr s)
  omega

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
