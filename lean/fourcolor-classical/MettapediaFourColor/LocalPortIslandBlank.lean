import MettapediaFourColor.LocalPortIslandRestore

/-!
# Counting uncovered corners

On the rim of an unmarked face, count the unmarked neighbours
and shift that set by one. The two sets cover the rim. Their
intersection counts exactly the corners with no mark at all.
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

def Blank (D : Data G) (A : Face D → Prop) (l : G.Dart) :=
  ¬ A (left D l) ∧ ¬ A (outer D l) ∧ ¬ A (tipAt D l)

def blanks (D : Data G) (A : Face D → Prop) (x : Face D) :=
  bare D A x ∩ (bare D A x).image (advance D)

theorem at_bare : m ∈ bare D A x ↔ left D m = x ∧ ¬ A (outer D m) := by
  rw [bare,Finset.mem_filter,Dual.on_rim]

theorem at_blank (u : ¬ A x) :
    advance D m ∈ blanks D A x ↔ left D m = x ∧ Blank D A m := by
  have inj : Function.Injective (advance D) := D.toRotationSystem.phi.injective
  have eq : advance D m ∈ (bare D A x).image (advance D) ↔ m ∈ bare D A x := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨_,h,e⟩ => inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩
  rw [blanks,Finset.mem_inter,eq,at_bare,at_bare,
    advance_left]
  unfold Blank tipAt
  constructor
  · rintro ⟨⟨e,h⟩,_,k⟩
    exact ⟨e,e.symm ▸ u,k,h⟩
  exact fun h => ⟨⟨h.1,h.2.2.2⟩,h.1,h.2.2.1⟩

include sphere g in
theorem count (free : Independent D A) (x : Face D) :
    (Dual.rim D x).card + (blanks D A x).card = 2 * (bare D A x).card := by
  let B := bare D A x
  have both : Dual.rim D x = B ∪ B.image (advance D) := by
    ext l
    rw [Dual.on_rim,Finset.mem_union,Finset.mem_image]
    constructor
    · intro h
      by_cases a : A (outer D l)
      · let k := D.toRotationSystem.phi.symm l
        have t : advance D k = l := Equiv.apply_symm_apply _ _
        have e : left D k = x := (advance_left k).symm.trans ((congrArg (left D) t).trans h)
        have no : ¬ A (outer D k) := fun b => free (turns sphere g k) b
          (show A (outer D (advance D k)) from t.symm ▸ a)
        exact .inr ⟨k,at_bare.mpr ⟨e,no⟩,t⟩
      exact .inl (at_bare.mpr ⟨h,a⟩)
    rintro (a|⟨k,w,rfl⟩)
    · exact (at_bare.mp a).1
    exact (advance_left k).trans (at_bare.mp w).1
  have inj : Function.Injective (advance D) := D.toRotationSystem.phi.injective
  change _ + (B ∩ B.image (advance D)).card = 2 * B.card
  rw [both,Finset.card_union_add_card_inter,Finset.card_image_of_injective B inj,two_mul]

def SingleBlank (D : Data G) (A : Face D → Prop) :=
  ∀ x, ¬ A x → (blanks D A x).card ≤ 1

def OddFace (D : Data G) (x : Face D) := ¬Even (Dual.rim D x).card

include sphere g in
theorem odd_corner (free : Independent D A) (one : SingleBlank D A) (q : Blank D A m) :
    OddFace D (left D m) := by
  have pos := Finset.card_pos.mpr (show (blanks D A (left D m)).Nonempty from
    ⟨_,(at_blank q.1).mpr ⟨rfl,q⟩⟩)
  have size := one _ q.1
  have eq := count sphere g free (left D m)
  rintro ⟨k,d⟩
  omega

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
