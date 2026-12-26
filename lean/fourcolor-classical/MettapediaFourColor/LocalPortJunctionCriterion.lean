import MettapediaFourColor.LocalPortJunctionFrame

/-!
# A common complete colouring from the junction test

The extension uses the given first pair and retains the
prescribed bits at all junctions in the second pair.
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

include sphere in
theorem realize (ok : OnPart (dualGraph D) A a) (bits : Bit (rest (dualGraph D) A) c) :
    whole D (paint A a c) := by
  intro l
  have e := link sphere l
  unfold paint
  split_ifs with h i i
  · exact fun eq => ok e h i (congrArg Prod.fst eq)
  · exact fun eq => one_ne_zero (show (1 : F2) = 0 from congrArg Prod.snd eq)
  · exact fun eq => zero_ne_one (show (0 : F2) = 1 from congrArg Prod.snd eq)
  exact fun eq => bits ⟨e,h,i⟩ (congrArg Prod.fst eq)

theorem read (ok : whole D (paint A a c)) : Bit (rest (dualGraph D) A) c := by
  intro i j e eq
  exact SideBit.proper ok e.1 (by simp [paint,e.2.1,e.2.2,eq])

include sphere g in
theorem criterion (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a) :
    (∃ c, whole D (paint A a c) ∧ ∀ x, S x → c x = k x) ↔
      Consistent (rest (dualGraph D) A) S (tag D a) k := by
  rw [← test (network sphere g five fr)]
  constructor
  · rintro ⟨c,h,fix⟩; exact ⟨c,read h,fix⟩
  rintro ⟨c,bits,fix⟩; exact ⟨c,realize sphere fr.proper bits,fix⟩

include sphere g in
theorem improve (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a)
    (ok : Consistent (rest (dualGraph D) A) S (tag D a) k)
    (state : Narrow G r W) : ∃ r', Better G r r' := by
  obtain ⟨_,h,_⟩ := (criterion sphere g five fr).mpr ok
  exact gain_of_tait g state (Chamber.colour sphere g h)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
