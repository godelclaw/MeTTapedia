import MettapediaFourColor.LocalPortBendPair

/-!
# Geometric supply of a bend in an embedded exterior

Read the two actual face cycles at a shared primal edge. The
third face at either endpoint gives the far end of the exchange.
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

variable {S : V → Prop} (ring : PortRing D S d) {b c : Face D → F2}

variable {x y k : Face D} {a : Bool}

def Flank (D : Data G) (x y k : Face D) :=
  ∃ e : G.Dart, left D e = x ∧ outer D e = k ∧
    (outer D (advance D e) = y ∨ outer D (advance D e.symm) = y)

include sphere g ring in
theorem supply (five : CyclicallyFiveEdgeConnected G)
    (off : x ∉ Set.range (left D ∘ d)) (adj : (Outside D S).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (free : k ∉ Set.range (left D ∘ d))
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (flank : Flank D x y k) :
    At (Outside D S) (left D ∘ d) x y k := by
  obtain ⟨_,m,keep,src,_⟩ := adj
  obtain ⟨e,base,side,place⟩ := flank
  have off' : ¬ (S e.symm.fst ∧ S e.symm.snd) :=
    fun h => avoids ring off src keep base h.1
  obtain ⟨r,R,zero⟩ := index base (show (Dual.rim D x).card = 7 from seven)
  obtain ⟨s,T,first⟩ := index (show left D e.symm = k from side)
    (show (Dual.rim D k).card = 5 from small)
  have f := extract sphere g ring five off src keep R
  have l := extract sphere g ring five free (show left D e.symm = k from side) off' T
  have a : advance D (r 6) = e := (R.next 6).trans zero
  have b : advance D (s 4) = e.symm := (T.next 4).trans first
  have p : s 1 = advance D e.symm := (T.next 0).symm.trans (congrArg (advance D) first)
  have q : r 1 = advance D e := (R.next 0).symm.trans (congrArg (advance D) zero)
  apply either free f l
  · exact (congrArg (outer D) zero).trans side
  · exact (congrArg (outer D) first).trans base
  · simp only [Function.comp_apply,p,← a,preceding sphere g]
  · have eq := preceding sphere g (s 4)
    rw [b] at eq
    exact (congrArg (outer D) q).trans eq
  simp only [Function.comp_apply,p,q]
  exact place.imp Eq.symm Eq.symm

include sphere g ring in
theorem opening (five : CyclicallyFiveEdgeConnected G)
    (adj : (Outside D S).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (free : k ∉ Set.range (left D ∘ d))
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (flank : Flank D x y k)
    (turn : Swap (Outside D S) (left D ∘ d) a b c x y) :
    Wins (Outside D S) (left D ∘ d) (move a b x k) ∨
      Wins (Outside D S) (left D ∘ d) (move (!a) c x k) := by
  obtain ⟨_,_,_,_,_,_,_,corner⟩ := supply sphere g ring five (offX turn) adj
    seven free small flank
  exact repair corner turn (PortRing.planar sphere g ring).divides


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
