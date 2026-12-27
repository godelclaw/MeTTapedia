import MettapediaFourColor.LocalPortIslandPropagation

/-!
# Connected jumps and the limit of one missing corner

If no vertex meets three odd faces, any uncovered corner lies on
an unmarked even face. Parity forces a second uncovered corner there.
In the connected case this applies to every independent marking.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Islands

open Junction.Opposite EndPiece

include sphere g in
theorem repeat_even (free : Independent D A) (q : Blank D A m)
    (even : Even (Dual.rim D (left D m)).card) :
    2 ≤ (blanks D A (left D m)).card := by
  have pos := Finset.card_pos.mpr (show (blanks D A (left D m)).Nonempty from
    ⟨_,(at_blank q.1).mpr ⟨rfl,q⟩⟩)
  have eq := count sphere g free (left D m)
  obtain ⟨i,h⟩ := even
  omega

include sphere g in
theorem exposed (free : Independent D A) (conn : (jumps D).Preconnected) :
    ∃ l, Blank D A l := by
  by_contra! h
  have p : Cover D A := fun l => (one_or_none sphere g free l).resolve_right (h l)
  obtain ⟨i,u⟩ := some_odd sphere g
  obtain ⟨l,e⟩ := exists_dartOrbitFace_eq D.toRotationSystem i
  have at_l : A (left D l) := (congrArg A (show left D l = i from e)).mpr (odd_forced p u)
  exact split_link p at_l (conn _ _)

include sphere g in
theorem shared_face (free : Independent D A) (conn : (jumps D).Preconnected)
    (quiet : ∀ l, ¬ ThreeOdd D l) :
    ∃ i, ¬ A i ∧ Even (Dual.rim D i).card ∧ 2 ≤ (blanks D A i).card := by
  obtain ⟨l,u⟩ := exposed sphere g free conn
  have give (n : G.Dart) (m : Blank D A n) (e : Even (Dual.rim D (left D n)).card) :
      ∃ i, ¬ A i ∧ Even (Dual.rim D i).card ∧ 2 ≤ (blanks D A i).card :=
    ⟨_,m.1,e,repeat_even sphere g free m e⟩
  by_cases a : Even (Dual.rim D (left D l)).card
  · exact give l u a
  have v := turn_blank sphere g u
  by_cases b : Even (Dual.rim D (tipAt D l)).card
  · exact give _ v b
  have c : Even (Dual.rim D (outer D l)).card :=
    Classical.byContradiction fun d => quiet l ⟨a,d,b⟩
  apply give _ (turn_blank sphere g v)
  change Even (Dual.rim D (outer D (advance D (advance D l).symm))).card
  rw [preceding sphere g]
  exact c

include sphere g in
theorem canonical_gain (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (ch : Check D (marks D)) : ∃ q, Better G r q :=
  gain sphere g five state ch

include sphere g in
theorem canonical_colour (five : CyclicallyFiveEdgeConnected G)
    (ch : Check D (marks D)) : TaitColorable G := by
  obtain ⟨c⟩ := supplied (test sphere g five ch) (automatic_degree sphere g ch.free)
  exact Chamber.colour sphere g (restore_all sphere ch.free c)

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
