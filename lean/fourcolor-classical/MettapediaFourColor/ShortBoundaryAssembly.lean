import MettapediaFourColor.ShortBoundaryOriginal
import MettapediaFourColor.FourCyclePieces

/-!
# A single vertex of unbounded degree in each indecomposable piece
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

/-- Only one vertex can have more than six neighbours. -/
def OneHigh (A : SimpleGraph V) : Prop :=
  ∀ a b, 7 ≤ A.degree a → 7 ≤ A.degree b → a = b

omit [DecidableEq V] in
theorem inherited {W : Type} [Fintype W] {H : SimpleGraph W}
    (cut : Below G H) (only : OneHigh G) : OneHigh H := by
  obtain ⟨i,m⟩ := cut
  have bound (x : W) : H.degree x ≤ G.degree (i x) := by
    have le := m x
    rwa [ncardDegree,ncardDegree] at le
  intro a b x y
  exact i.injective (only _ _ (x.trans (bound _)) (y.trans (bound _)))

/-- Every residual case has a capped core with at least two large vertices.
The order on smaller calls remembers distinct original vertices. -/
def Needed (A : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    (r : Data B), SphericalSixStarSupply.Sphere B r →
    Below A B → Core B → Capped B → ¬OneHigh B → Smaller B → B.Colorable 4

omit [Fintype V] [DecidableEq V] in
theorem induction_below (solve : Needed G) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      (r : Data H), SphericalSixStarSupply.Sphere H r →
      Below G H → Nat.card H.Dart = n → H.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ H r s lower count
  have smaller : Smaller H := by
    intro U _ _ K t geo lt m
    exact ih _ (lt.trans_eq count) K t geo (lower.trans m) rfl
  by_contra no
  have cause := core r s smaller no
  have cap := caps r s cause smaller no
  have many : ¬ OneHigh H := fun h => no (one r s cause cap h)
  exact no (solve H r s lower cause cap many smaller)

include sphere in
theorem assemble (solve : Needed G) : G.Colorable 4 :=
  induction_below solve _ G rotation sphere ⟨Function.Embedding.refl _,fun _ => le_rfl⟩ rfl

include sphere in
theorem colourable (only : OneHigh G) : G.Colorable 4 := by
  apply assemble rotation sphere
  intro W _ _ B r geo cut _ _ many _
  exact False.elim (many (inherited cut only))

/-- Degrees are measured inside each maximal piece, before gluing.
Different pieces may qualify for different reasons. -/
def Pieces (A : SimpleGraph V) : Prop :=
  ∀ s : Finset V, IsMaximalAtom A Finset.univ s → 4 < s.card →
    OneHigh (A.induce (s : Set V)) ∨
    (∀ v, Even ((A.induce (s : Set V)).degree v)) ∨
    IntrinsicFanAssembly.AntiprismPiece A s

include sphere in
theorem pieces_colourable (parts : Pieces G) : G.Colorable 4 := by
  have each (s : Finset V) (atom : IsMaximalAtom G Finset.univ s) :
      (G.induce (s : Set V)).Colorable 4 := by
    by_cases small : s.card ≤ 4
    · exact IntrinsicEulerianPieces.base_colourable G (Or.inl small)
    obtain ⟨r,geo⟩ := SphericalAtomGeometry.maximal_sphere G rotation sphere s atom
      (lt_of_not_ge small)
    rcases parts s atom (lt_of_not_ge small) with low | even | antiprism
    · exact colourable r geo low
    · refine IntrinsicEulerianPieces.base_colourable G (Or.inr ⟨r,geo,fun v => ?_⟩)
      exact (congrArg Even ((G.induce (s : Set V)).degree_instance_independent v _ _)).mp (even v)
    · exact IntrinsicFanAssembly.base_colourable G (Or.inr antiprism)
  obtain ⟨c⟩ := colorable_of_atoms G each
  exact ⟨.mk (fun v => c ⟨v,Finset.mem_univ v⟩) (fun edge => c.valid edge)⟩

end
end FourColor.ShortBoundary
