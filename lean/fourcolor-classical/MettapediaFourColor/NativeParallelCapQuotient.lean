import MettapediaFourColor.NativeParallelCapResource

/-!
# A parallel cap retains the exact source quotient graph

Every retained vertex is fixed. The discarded shore is collapsed into the
marked core. No outside edge is invented or lost: an edge crossing the
shore can meet the retained shore only at the two seam endpoints, which
already form an edge. Composition transports any prior source quotient.
This graph observation does not alone reconstruct a colouring or supply
an original curvature development.
-/
namespace FourColor.NativeParallelCapQuotient
open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (F : NativeParallelCapGeometry.Form R a b side separates)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

local notation "L" => labels R a b geometry side separates F
local notation "c" => core R a b geometry side separates F
local notation "h" => tip R a b geometry side separates F
local notation "A" => NativeFaceShores.left R (boundary R a) side
local notation "B" => NativeFaceShores.right R (boundary R a) side

/-- This is the actual retraction onto retained cap vertices. -/
def collapse (v : V) : Orbit F.map.node :=
  if found : ∃ w, L w = v then found.choose else c

theorem retained (v : Orbit F.map.node) :
    collapse R a b geometry side separates F (L v) = v := by
  unfold collapse
  split
  next found =>
    exact labels_injective R a b geometry side separates F (Classical.choose_spec found)
  next missing => exact (missing ⟨v,rfl⟩).elim

theorem absent (v : V) (missing : ¬ ∃ w, L w = v) :
    collapse R a b geometry side separates F v = c := by
  simp only [collapse, dite_eq_right missing]

theorem image_iff (v : V) : (∃ w, L w = v) ↔ v ∈ A := by
  constructor
  · rintro ⟨w,rfl⟩
    exact NativeFaceSideShore.member R (boundary R a) side
      (rawLabels R a b geometry side separates F w)
  · intro member
    obtain ⟨x,label,kept⟩ := NativeFaceSideShore.incident R (boundary R a) side (cut R a b)
      separates (boundary_incident R a b) v member
    let w : NativeFaceSideRotation.Vertex R side := ⟨v,⟨x,kept,label⟩⟩
    refine ⟨(rawLabels R a b geometry side separates F).symm w,?_⟩
    exact congrArg Subtype.val ((rawLabels R a b geometry side separates F).apply_symm_apply w)

include source target geometry separates in
theorem crossing {u v : V} (edge : (rotationPrimalGraph R).Adj u v)
    (outside : u ∉ A) (inside : v ∈ A) : v ∈ boundary R a := by
  have cover := NativeFaceShores.cover R geometry (boundary R a) side
  have inOther : u ∈ B := by
    have member : u ∈ A ∪ B := by rw [cover]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp member).resolve_left outside
  by_contra off
  have notOther : v ∉ B := by
    intro both
    have intersection := Finset.mem_inter.mpr ⟨inside,both⟩
    rw [NativeFaceShores.intersection R geometry (boundary R a) (cut R a b) side
      (endpoints R a b source target) separates] at intersection
    exact off intersection
  exact NativeFaceShores.no_cross R geometry (boundary R a) (cut R a b) side
    (endpoints R a b source target) separates inside notOther inOther outside edge.symm

variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "q" => collapse R a b geometry side separates F

include source target geometry in
theorem projected_edge {u v : V} (edge : (rotationPrimalGraph R).Adj u v)
    (different : q u ≠ q v) : (rotationPrimalGraph S).Adj (q u) (q v) := by
  by_cases first : ∃ x, L x = u
  · obtain ⟨x,rfl⟩ := first
    rw [retained] at different ⊢
    by_cases second : ∃ y, L y = v
    · obtain ⟨y,rfl⟩ := second
      rw [retained] at different ⊢
      exact (NativeParallelCapFrame.adjacency R a b source target geometry side separates
        F outer x y).mpr edge
    · rw [absent R a b geometry side separates F v second] at different ⊢
      have onSeam := crossing R a b source target geometry side separates edge.symm
        (fun member => second ((image_iff R a b geometry side separates F v).mpr member))
        ((image_iff R a b geometry side separates F (L x)).mp ⟨x,rfl⟩)
      simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at onSeam
      rcases onSeam with atCore | atTip
      · have same := labels_injective R a b geometry side separates F
          (atCore.trans (label_core R a b geometry side separates F).symm)
        exact (different same).elim
      · have same := labels_injective R a b geometry side separates F
          (atTip.trans (label_tip R a b geometry side separates F).symm)
        rw [same]
        exact (NativeParallelCapFrame.seam_edge R a b source target geometry side separates
          F outer).symm
  · rw [absent R a b geometry side separates F u first] at different ⊢
    by_cases second : ∃ y, L y = v
    · obtain ⟨y,rfl⟩ := second
      rw [retained] at different ⊢
      have onSeam := crossing R a b source target geometry side separates edge
        (fun member => first ((image_iff R a b geometry side separates F u).mpr member))
        ((image_iff R a b geometry side separates F (L y)).mp ⟨y,rfl⟩)
      simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at onSeam
      rcases onSeam with atCore | atTip
      · have same := labels_injective R a b geometry side separates F
          (atCore.trans (label_core R a b geometry side separates F).symm)
        exact (different same.symm).elim
      · have same := labels_injective R a b geometry side separates F
          (atTip.trans (label_tip R a b geometry side separates F).symm)
        rw [same]
        exact NativeParallelCapFrame.seam_edge R a b source target geometry side separates F outer
    · exact (different (by rw [absent R a b geometry side separates F v second])).elim

include source target geometry in
theorem graph : (rotationPrimalGraph R).map q = rotationPrimalGraph S := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,atX,atY⟩
    have mapped := projected_edge R a b source target geometry side separates F outer edge
      (by rwa [atX,atY])
    rwa [atX,atY] at mapped
  · intro edge
    have mapped := SimpleGraph.map_adj_apply' (f := q)
      ((NativeParallelCapFrame.adjacency R a b source target geometry side separates
        F outer u v).mp edge) (by simpa only [retained] using edge.ne)
    simpa only [retained] using mapped


theorem inverse_away (v : V) (away : q v ≠ c) : L (q v) = v := by
  by_cases found : ∃ w, L w = v
  · obtain ⟨w,rfl⟩ := found
    rw [retained]
  · exact (away (absent R a b geometry side separates F v found)).elim

theorem outside_injective {u v : V} (same : q u = q v) (away : q u ≠ c) : u = v := by
  calc
    u = L (q u) := (inverse_away R a b geometry side separates F u away).symm
    _ = L (q v) := congrArg L same
    _ = v := inverse_away R a b geometry side separates F v (same ▸ away)

theorem core_fibre (v : V) : q v = c ↔ v = R.vertOf a ∨ v ∉ A := by
  constructor
  · intro same
    by_cases member : v ∈ A
    · left
      obtain ⟨w,label⟩ := (image_iff R a b geometry side separates F v).mpr member
      have atCore : w = c := by rw [← label,retained] at same; exact same
      exact label.symm.trans ((congrArg L atCore).trans
        (label_core R a b geometry side separates F))
    · exact Or.inr member
  · rintro (atCore | outside)
    · rw [atCore,← label_core R a b geometry side separates F,retained]
    · exact absent R a b geometry side separates F v
        (fun found => outside ((image_iff R a b geometry side separates F v).mp found))

theorem onto : Function.Surjective q := fun v =>
  ⟨L v,retained R a b geometry side separates F v⟩

include source target geometry in
/-- An exact prior source image remains exact after taking the cap. -/
theorem source_graph {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R) :
    G.map (q ∘ original) = rotationPrimalGraph S := by
  rw [← SimpleGraph.map_map,observed,graph R a b source target geometry side separates F outer]

/-- The source region grows by exactly the discarded shore, with no
    replacement of a geometric vertex by an unrelated parity token. -/
theorem source_region {W : Type} (original : W → V) :
    {w | q (original w) = c} =
      {w | original w = R.vertOf a} ∪ {w | original w ∉ A} := by
  ext w
  exact core_fibre R a b geometry side separates F (original w)

theorem source_outside_injective {W : Type} (original : W → V)
    (faithful : ∀ u v, original u ≠ R.vertOf a → original v ≠ R.vertOf a →
      original u = original v → u = v) {u v : W}
    (same : q (original u) = q (original v)) (away : q (original u) ≠ c) : u = v := by
  have first : original u ≠ R.vertOf a := by
    intro equal
    exact away ((core_fibre R a b geometry side separates F (original u)).mpr (Or.inl equal))
  have second : original v ≠ R.vertOf a := by
    intro equal
    exact (same ▸ away)
      ((core_fibre R a b geometry side separates F (original v)).mpr (Or.inl equal))
  exact faithful u v first second (outside_injective R a b geometry side separates F same away)

end
end FourColor.NativeParallelCapQuotient
