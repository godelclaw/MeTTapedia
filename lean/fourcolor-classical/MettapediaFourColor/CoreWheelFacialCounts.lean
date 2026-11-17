import MettapediaFourColor.CoreWheelDigonClassification

/-!
# Exact exterior incidence counts of a matched wheel carrier

The owned boundary positions make the free vertices distinct. Every free
vertex has exactly two outgoing digon darts; other exterior vertices have
none. All original exterior darts survive the initial quotient. Partitioning
them into triangular and digonal faces gives the exact loss of zero or two
incidences in the triangular normal form.
-/
namespace FourColor.CoreWheelFacialCounts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q
local notation "a" i =>
  CoreWheelLowNormalization.originalDart rotation geometry d degree profile even i

def freePort (i : EvenWheelBoundaryReading.Index n) :
    EvenWheelBoundaryReading.Port rotation d (n := n) :=
  ⟨i,⟨⟨4,by rw [profile i]; decide⟩,(by change 3 ≤ 4; omega),
    by
      change 5 < G.degree (EvenWheelBoundaryReading.petal rotation d i)
      rw [profile i]
      decide⟩⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem free_port_value (i : EvenWheelBoundaryReading.Index n) :
    EvenWheelBoundaryReading.boundary rotation d geometry.cyclic degree geometry.triangular
      (freePort rotation d profile i) = (P).free i := by
  rw [CoreWheelEntry.free_value]
  rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem free_injective : Function.Injective (P).free := by
  intro i j same
  have values := (free_port_value rotation geometry d degree profile even i).trans
    (same.trans (free_port_value rotation geometry d degree profile even j).symm)
  have ports := EvenWheelBoundaryReading.boundary_injective rotation d geometry.cyclic
    degree geometry.triangular geometry.triangle_facial geometry.four_cycle_chord values
  exact congrArg Sigma.fst ports

def star (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => q x.val.fst = q v)

def digons (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => (H).face ((H).face x) = x ∧ q x.val.fst = q v)

def triangles (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => (H).face ((H).face ((H).face x)) = x ∧ q x.val.fst = q v)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem central_returns (i : EvenWheelBoundaryReading.Index n) :
    (H).face ((H).face (a i)) = a i := by
  have guards := CoreWheelNativeDigon.face_guards rotation geometry d degree profile even i
  exact QuotientDigonDeletion.face_returns rotation geometry.triangular q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1 guards.2

theorem free_digons (i : EvenWheelBoundaryReading.Index n) :
    digons rotation geometry d degree profile even ((P).free i) =
      {(H).edge (a i),(H).face (a i)} := by
  ext x
  simp only [digons,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨two,label⟩
    have away : q x.val.fst ≠ q (P).hub := by
      rw [label]
      exact JointWheelQuotient.quotient_free_ne_hub
        (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
    obtain ⟨j,first | second⟩ :=
      CoreWheelDigonClassification.outside_digon rotation geometry d degree profile even x away two
    · have source := (CoreWheelLowNormalization.source_pair
        rotation geometry d degree profile even j).1
      have same : q ((P).free j) = q ((P).free i) := by
        rw [← source,← first]
        exact label
      have vertices := CoreRemoteQuotient.singleton q (P).hub (CoreWheelRemote.single_core P)
        (JointWheelQuotient.quotient_free_ne_hub
          (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () j) same
      have indices := free_injective rotation geometry d degree profile even vertices
      subst j
      exact Or.inl first
    · have source := (CoreWheelLowNormalization.source_pair
        rotation geometry d degree profile even j).2.1
      have same : q ((P).free j) = q ((P).free i) := by
        rw [← source,← second]
        exact label
      have vertices := CoreRemoteQuotient.singleton q (P).hub (CoreWheelRemote.single_core P)
        (JointWheelQuotient.quotient_free_ne_hub
          (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () j) same
      have indices := free_injective rotation geometry d degree profile even vertices
      subst j
      exact Or.inr second
  · rintro (rfl | rfl)
    · exact ⟨CoreWheelAdjacentDigons.opposite_returns rotation geometry d degree profile even i,
        congrArg q (CoreWheelLowNormalization.source_pair
          rotation geometry d degree profile even i).1⟩
    · exact ⟨congrArg (H).face (central_returns rotation geometry d degree profile even i),
        congrArg q (CoreWheelLowNormalization.source_pair
          rotation geometry d degree profile even i).2.1⟩

theorem free_digon_count (i : EvenWheelBoundaryReading.Index n) :
    (digons rotation geometry d degree profile even ((P).free i)).card = 2 := by
  rw [free_digons]
  exact Finset.card_pair (fun same =>
    (CoreWheelLowNormalization.source_pair rotation geometry d degree profile even i).2.2
      (congrArg Subtype.val same))

theorem no_free_digons (v : V) (away : q v ≠ q (P).hub)
    (notFree : ∀ i, v ≠ (P).free i) : digons rotation geometry d degree profile even v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨two,label⟩ := (Finset.mem_filter.mp member).2
  have outside : q x.val.fst ≠ q (P).hub := fun same => away (label.symm.trans same)
  obtain ⟨i,first | second⟩ :=
    CoreWheelDigonClassification.outside_digon rotation geometry d degree profile even x outside two
  · have source := (CoreWheelLowNormalization.source_pair
      rotation geometry d degree profile even i).1
    rw [first,source] at label
    exact notFree i (CoreRemoteQuotient.singleton q (P).hub
      (CoreWheelRemote.single_core P) away label.symm)
  · have source := (CoreWheelLowNormalization.source_pair
      rotation geometry d degree profile even i).2.1
    rw [second,source] at label
    exact notFree i (CoreRemoteQuotient.singleton q (P).hub
      (CoreWheelRemote.single_core P) away label.symm)

omit [DecidableEq V] in
theorem star_count (v : V) (away : q v ≠ q (P).hub) :
    (star rotation geometry d degree profile even v).card = G.degree v := by
  have count : (star rotation geometry d degree profile even v).card =
      (Finset.univ.filter fun x : G.Dart => x.fst = v).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x member
      have label := (Finset.mem_filter.mp member).2
      have source := (CoreRemoteQuotient.singleton q (P).hub
        (CoreWheelRemote.single_core P) away label.symm).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,source⟩
    · intro x _ y _ same
      exact Subtype.ext same
    · intro x member
      have source := (Finset.mem_filter.mp member).2
      let y : {e : G.Dart // QuotientDartGeometry.keep q e} :=
        ⟨x,CoreWheelDigonClassification.outside_keep
        rotation geometry d degree profile even v away x source⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg q source⟩,rfl⟩
  rw [G.dart_fst_fiber_card_eq_degree] at count
  exact count.trans (G.degree_instance_independent v _ _)

theorem partition (v : V) :
    (triangles rotation geometry d degree profile even v).card +
      (digons rotation geometry d degree profile even v).card =
      (star rotation geometry d degree profile even v).card := by
  let A := star rotation geometry d degree profile even v
  let cubic (x : {e : G.Dart // QuotientDartGeometry.keep q e}) :=
    (H).face ((H).face ((H).face x)) = x
  have first : A.filter cubic = triangles rotation geometry d degree profile even v := by
    ext x
    simp only [A,star,triangles,Finset.mem_filter,Finset.mem_univ,true_and,cubic]
    exact and_comm
  have second : A.filter (fun x => ¬ cubic x) =
      digons rotation geometry d degree profile even v := by
    ext x
    have periods : ¬ cubic x ↔ (H).face ((H).face x) = x := by
      constructor
      · exact (CoreWheelNormalization.short_faces rotation geometry.triangular q x).resolve_right
      · intro two three
        change (H).face ((H).face ((H).face x)) = x at three
        rw [two] at three
        exact PairedDigonFaces.face_ne H
          (QuotientDartGeometry.plain rotation geometry.triangular q)
          (QuotientDartGeometry.loopless rotation geometry.triangular q) x three
    simp only [A,star,digons,Finset.mem_filter,Finset.mem_univ,true_and,periods]
    exact and_comm
  have count := Finset.card_filter_add_card_filter_not (s := A) cubic
  rw [first,second] at count
  exact count

end
end FourColor.CoreWheelFacialCounts
