import MettapediaFourColor.NativeParallelCapQuotient
import MettapediaFourColor.NativePuncturedConnectivity
import MettapediaFourColor.SourceConnectedFibres

/-!
# Parallel caps contract a connected region of the actual source graph

The discarded cap minus its retained seam tip is connected by the native
puncture theorem. Its faithful labels give exactly the new core fibre.
All other fibres are singletons. These properties compose with the exact
original source image and its already connected fibres.
-/
namespace FourColor.NativeParallelConnectedFibres
open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local notation "c" => core R a b geometry side separates F
local notation "q" => NativeParallelCapQuotient.collapse R a b geometry side separates F
local notation "A" => NativeFaceShores.left R (boundary R a) side
local notation "B" => NativeFaceShores.right R (boundary R a) side
def region : Set V := fun v => q v = c
local notation "K" => region R a b geometry side separates F

include source target geometry separates in
theorem core_set : K = {v | v ∈ B ∧ v ≠ R.vertOf (R.alpha a)} := by
  ext v
  change q v = c ↔ v ∈ B ∧ v ≠ R.vertOf (R.alpha a)
  rw [NativeParallelCapQuotient.core_fibre R a b geometry side separates F v]
  constructor
  · rintro (atCore | outside)
    · subst v
      exact ⟨by simp [NativeFaceShores.right,boundary],R.no_self_loops a⟩
    · have cover := NativeFaceShores.cover R geometry (boundary R a) side
      have member : v ∈ A ∪ B := by rw [cover]; exact Finset.mem_univ _
      refine ⟨(Finset.mem_union.mp member).resolve_left outside,?_⟩
      intro same
      subst v
      exact outside (by simp [NativeFaceShores.left,boundary])
  · rintro ⟨member,notTip⟩
    by_cases inside : v ∈ A
    · have both := Finset.mem_inter.mpr ⟨inside,member⟩
      rw [NativeFaceShores.intersection R geometry (boundary R a) (cut R a b) side
        (endpoints R a b source target) separates] at both
      simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at both
      exact Or.inl (both.resolve_right notTip)
    · exact Or.inr inside

include source target geometry separates different in
theorem core_connected : ((rotationPrimalGraph R).induce K).Connected := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry opposite reverse
    different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let raw := NativeParallelCapGeometry.raw R a b opposite reverse
  obtain ⟨other,_⟩ := N.onto
    (raw.vertOf (NativeParallelCapGeometry.outer R a b opposite reverse))
  let T := NativeTriangularRealization.rotation N.toForm other
  let M := labels R a b geometry opposite reverse N
  let tip := NativeParallelCapTriangles.tip R a b geometry opposite reverse N
  have rightShore : NativeFaceShores.left R (boundary R a) opposite = B := by
    ext v
    simp only [opposite,NativeFaceShores.left,NativeFaceShores.right]
  have range (v : V) : (∃ w, M w = v) ↔ v ∈ B := by
    rw [← rightShore]
    exact NativeParallelCapQuotient.image_iff R a b geometry opposite reverse N v
  have member (v : Orbit N.map.node) (away : v ≠ tip) : M v ∈ K := by
    rw [core_set R a b source target geometry side separates F]
    refine ⟨(range (M v)).mp ⟨v,rfl⟩,?_⟩
    intro same
    apply away
    exact labels_injective R a b geometry opposite reverse N
      (same.trans (label_tip R a b geometry opposite reverse N).symm)
  let morphism : ((rotationPrimalGraph T).induce {v | v ≠ tip}) →g
      (rotationPrimalGraph R).induce K :=
    ⟨fun v => ⟨M v.val,member v.val v.property⟩,fun edge =>
      (NativeParallelCapFrame.adjacency R a b source target geometry opposite reverse
        N other _ _).mp edge⟩
  have onto : Function.Surjective morphism := by
    intro v
    have info := (Set.ext_iff.mp (core_set R a b source target geometry side separates F)
      v.val).mp v.property
    obtain ⟨w,label⟩ := (range v.val).mpr info.1
    have away : w ≠ tip := by
      intro same
      apply info.2
      exact label.symm.trans ((congrArg M same).trans
        (label_tip R a b geometry opposite reverse N))
    exact ⟨⟨w,away⟩,Subtype.ext label⟩
  exact SimpleGraph.Connected.map morphism onto
    (NativePuncturedConnectivity.supplied T tip
      (NativeTriangularRealization.geometry N.toForm other))

theorem single_core : SourceConnectedFibres.SingleCore q c := by
  intro u v same
  by_cases atCore : q u = c
  · exact Or.inr atCore
  · exact Or.inl (NativeParallelCapQuotient.outside_injective R a b geometry side separates
      F same atCore)

include source target geometry separates different in
theorem connected_fibres : SourceConnectedFibres.Connected (rotationPrimalGraph R) q :=
  SourceConnectedFibres.of_single_core (rotationPrimalGraph R) q c
    (single_core R a b geometry side separates F)
    (core_connected R a b source target geometry side separates different F).preconnected

variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer

include source target geometry separates different in
/-- Connected original fibres survive this actual cap operation. -/
theorem from_source {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R)
    (fibres : SourceConnectedFibres.Connected G original) :
    SourceConnectedFibres.Connected G (q ∘ original) := by
  apply SourceConnectedFibres.comp G original fibres q
  rw [observed]
  exact connected_fibres R a b source target geometry side separates different F

end
end FourColor.NativeParallelConnectedFibres
