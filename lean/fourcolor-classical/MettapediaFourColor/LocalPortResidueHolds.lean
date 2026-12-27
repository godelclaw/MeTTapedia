import MettapediaFourColor.LocalPortResidueEight
import MettapediaFourColor.LocalPortResidueSupply
import MettapediaFourColor.LocalPortOddStage

/-!
# The fourth name as an exact set

The triangle equations characterize the prescribed class in both
directions. Growing the class can only help while it stays independent.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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


open Junction.Opposite SphericalTurns



def Holds (D : Data G) (A : Face D → Prop) (b : Ink) :=
  ∃ q, Vertex.Proper (dualGraph D) q ∧ ∀ x, q x = b ↔ A x

theorem another (b : Ink) (i : Ink) (off : i ≠ b) : ∃ t : K, ink t + b = i := by
  exact (show ∀ b i : Ink, i ≠ b → ∃ t : Fin 3, palette t + b = i by decide +kernel) b i off

include sphere in
theorem holds_exact (a : Apart (sphereDual sphere) A) (name : Ink) :
    Holds D A name ↔ Works (space (sphereDual sphere) A) (demands (sphereDual sphere) A) := by
  have geo := CubicDualGeometry.geometry _
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere) sphere
  rw [exact_works geo a]
  constructor
  · rintro ⟨q,h,e⟩
    have choices (x : Face D) : ∃ i : K, ¬ A x → ink i + name = q x := by
      by_cases j : A x
      · exact ⟨0,fun l => (l j).elim⟩
      obtain ⟨i,t⟩ := another name (q x) (mt (e x).mp j)
      exact ⟨i,fun _ => t⟩
    choose w hw using choices
    refine ⟨w,fun d u eq => h (SideBit.link sphere d) ?_⟩
    exact (hw _ u.1).symm.trans ((congrArg (fun t => ink t + name) eq).trans (hw _ u.2))
  rintro ⟨w,h⟩
  let q (x : Face D) := if A x then name else ink (w x) + name
  have kept (x : Face D) : q x = name ↔ A x := by
    unfold q
    split
    · simp [*]
    simp [*,show ink (w x) ≠ 0 from avoids_zero _]
  refine ⟨q,?_,kept⟩
  rintro _ _ ⟨_,d,_,rfl,rfl⟩ eq
  have off : ¬ A (left D d) := fun i =>
    a d i ((kept (outer D d)).mp (eq.symm.trans ((kept _).mpr i)))
  have out : ¬ A (outer D d) := fun j =>
    off ((kept _).mp (eq.trans ((kept _).mpr j)))
  dsimp only [q] at eq
  rw [ite_eq_right off,ite_eq_right out] at eq
  exact h d ⟨off,out⟩ (ink_eq _ _ (add_right_cancel eq))

include sphere in
theorem enlarge {i j : Ink} (a : Apart (sphereDual sphere) A)
    (b : Apart (sphereDual sphere) S) (sub : ∀ x, A x → S x) (ok : Holds D A i) :
    Holds D S j := by
  have geo := CubicDualGeometry.geometry _
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere) sphere
  obtain ⟨w,h⟩ := (exact_works geo a).mp ((holds_exact sphere a i).mp ok)
  exact (holds_exact sphere b j).mpr ((exact_works geo b).mpr
    ⟨w,fun d l => h d ⟨mt (sub _) l.1,mt (sub _) l.2⟩⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
