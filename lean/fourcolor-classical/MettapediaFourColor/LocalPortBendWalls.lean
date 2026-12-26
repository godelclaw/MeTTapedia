import MettapediaFourColor.LocalPortBendBoth

/-!
# Two large flanks with different bits

For the residual heptagon exchange the faces immediately before
and after the changing neighbour are distinct. Their bits are
opposite, since the six unchanged positions alternate. Each must
have size at least seven in a hexagon-free sphere without gain.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

def Walls (D : Data G) (x y : Face D) (c : Face D → F2) :=
  ∃ k w, Flank D x y k ∧ Flank D x y w ∧ c k ≠ c w ∧
    7 ≤ ShortFaces.size D.toRotationSystem k ∧
    7 ≤ ShortFaces.size D.toRotationSystem w

private theorem opposite (s : Fin 7 → F2)
    (e : ∀ i, i ≠ 0 → i ≠ 6 → s i ≠ s (i + 1)) : s 1 ≠ s 6 :=
  (show ∀ a b c d f g : F2, a ≠ b → b ≠ c → c ≠ d → d ≠ f → f ≠ g →
    a ≠ g by decide +kernel) _ _ _ _ _ _ (e 1 (by decide) (by decide))
      (e 2 (by decide) (by decide)) (e 3 (by decide) (by decide))
      (e 4 (by decide) (by decide)) (e 5 (by decide) (by decide))

include sphere g in
theorem flanks (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (none : NoSix D)
    (turn : Swap (outsideGraph D v) (row b) a c c' x y)
    (adj : (outsideGraph D v).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (no : ∀ k, Flank D x y k → ShortFaces.size D.toRotationSystem k ≠ 5) :
    Walls D x y c := by
  obtain ⟨_,m,kept,atX,endY⟩ := adj
  obtain ⟨r,R,zero⟩ := index atX (show (Dual.rim D x).card = 7 from seven)
  have w := extract sphere g (ordered sphere g b f) five (offX turn) atX kept R
  let v' := outer D ∘ r
  have end0 : v' 0 = y := (congrArg (outer D) zero).trans endY
  have first : Flank D x y (v' 1) := by
    refine ⟨r 1,R.mem _,rfl,.inr ?_⟩
    have e : advance D m = r 1 := (congrArg (advance D) zero.symm).trans (R.next 0)
    rw [← e,preceding sphere g,endY]
  have last : Flank D x y (v' 6) := by
    refine ⟨r 6,R.mem _,rfl,.inl ?_⟩
    rw [R.next]
    exact end0
  have size (i) (p : Flank D x y i) : 7 ≤ ShortFaces.size D.toRotationSystem i := by
    have := no i p
    have := none i
    have := Contact.girth D sphere g i
    omega
  refine ⟨_,_,first,last,opposite (c ∘ v') ?_,size _ first,size _ last⟩
  have ne (j : Fin 7) (h : j ≠ 0) : v' j ≠ y := by
    rw [← end0]
    exact w.inj.ne h
  intro i i0 i6
  exact turn.neighbours (w.base i) (w.base (i+1)) (w.next i)
    (ne _ i0) (ne _ ((show ∀ j : Fin 7, j ≠ 6 → j + 1 ≠ 0 by decide) i i6))


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
