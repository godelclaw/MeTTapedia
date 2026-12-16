import MettapediaFourColor.HingeRecognition

/-!
# Detecting an inserted ear from the expanded rotation

An input with 6m + 27 vertices has room for a six-column cylinder
with m + 2 internal rings and one extra vertex. Try each triangular
face of that one shortened-column model. A match determines the
embedding of the old vertices before any colouring is supplied.
-/

namespace FourColor.HingeCylinder.OneEar

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24RotationSystemPrimalGraphBacking
open SelectedFaceInsertions IndexedDiskReflection RotationMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev B (m : ℕ) := V (m + 2) 1
def sites (k : ℕ) := column k (k - 1)
abbrev base (m : ℕ) := model sites (m + 2)
abbrev G (m : ℕ) := rotationPrimalGraph (base m)

theorem base_geometry (m : ℕ) : EulerianSphere.Geometry (base m) :=
  (model_spec sites (m + 2)).choose_spec.sphere

theorem base_simple (m : ℕ) : Function.Injective (base m).endpoints :=
  SimpleSphericalBacking.endpoint_injective _ (fun x y eq =>
    (model_spec sites (m + 2)).choose_spec.simple x y
      (congrArg Prod.fst eq) (congrArg Prod.snd eq))

abbrev r (m : ℕ) := graphData (base m) (base_simple m)
theorem spherical (m : ℕ) : SphericalSixStarSupply.Sphere (G m) (r m) :=
  SimpleSphericalBacking.sphere _ (base_geometry m) (base_simple m)

theorem size (m : ℕ) : Fintype.card (B m) = 6 * m + 26 := by
  simp [B,V,CylinderDarts.Vertex,CylinderDarts.Row]
  omega

theorem large (m : ℕ) : 4 ≤ Fintype.card (B m) := by rw [size]; omega

abbrev Face (m : ℕ) := OrbitFace (r m).toRotationSystem
abbrev Carrier (m : ℕ) (f : Face m) :=
  ↥(↑(SelectedFaceInsertions.vertices (G m) (r m) {f}) :
    Set (GoertzelV24StellarRotationSystem.StellarVertex (r m).toRotationSystem))

local instance carrierEq (m : ℕ) (f : Face m) : DecidableEq (Carrier m f) :=
  fun _ _ => Subtype.instDecidableEq _ _

abbrev ear (m : ℕ) (f : Face m) := data (G m) (r m) (spherical m) (large m) {f}
abbrev expanded (m : ℕ) (f : Face m) := (ear m f).toRotationSystem

theorem geometry (m : ℕ) (f : Face m) : EulerianSphere.Geometry (expanded m f) :=
  EulerianSphere.ofSimple _ (sphere _ _ (spherical m) (large m) {f})

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} A E)

def index (A : Type) [Fintype A] := (Fintype.card A - 27) / 6

/-- Only the input size and the directed rotations enter this test. -/
def matchesAt (m : ℕ) : Bool :=
  decide (∃ f : Face m, (roots R (expanded m f)).Nonempty ∨
    (roots (reflect R) (expanded m f)).Nonempty)

def matchesInput := matchesAt R (index A)

omit [DecidableEq A] in
theorem index_eq {m : ℕ} {f : Face m}
    (e : A ≃ Carrier m f) :
    index A = m := by
  rw [index,Fintype.card_congr e,carrier_count,size,Finset.card_singleton]
  omega

theorem exact (g : EulerianSphere.Geometry R) :
    matchesInput R = true ↔ ∃ (m : ℕ) (f : Face m) (e : R.D ≃ (expanded m f).D),
        Aligned R (expanded m f) e ∨ Aligned (reflect R) (expanded m f) e := by
  rw [matchesInput,matchesAt,decide_eq_true_eq]
  constructor
  · rintro ⟨f,⟨d,hd⟩|⟨d,hd⟩⟩
    · obtain ⟨e,h,_⟩ := (exact_root R _ g (geometry _ f) d).mp hd
      exact ⟨_,f,e,.inl h⟩
    · obtain ⟨e,h,_⟩ := (exact_root _ _ (reflected R g) (geometry _ f) d).mp hd
      exact ⟨_,f,e,.inr h⟩
  · rintro ⟨m,f,e,h|h⟩
    · obtain ⟨v,_⟩ := RotationMatch.vertices R _ g (geometry m f) h
      rw [index_eq (m := m) (f := f) v]
      exact ⟨f,.inl ⟨_,found R _ h⟩⟩
    · obtain ⟨v,_⟩ := RotationMatch.vertices _ _ (reflected R g) (geometry m f) h
      rw [index_eq (m := m) (f := f) v]
      exact ⟨f,.inr ⟨_,found _ _ h⟩⟩

theorem detects (m : ℕ) (f : Face m) : matchesInput (expanded m f) = true :=
  (exact _ (geometry m f)).mpr ⟨m,f,Equiv.refl _,.inl ⟨fun _ => rfl, fun _ => rfl⟩⟩

def old (m : ℕ) (f : Face m) : B m ↪ Carrier m f where
  toFun v := ⟨.inl v, old_member _ _ _ v⟩
  inj' := fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)

def Returns (m : ℕ) : Prop :=
  Fintype.card R.D = Fintype.card (base m).D + 6 ∧
  ∃ i : G m ↪g rotationPrimalGraph R, ∀ C : (G m).Coloring Color,
    ∃ B' : (rotationPrimalGraph R).Coloring Color, ∀ x, B' (i x) = C x

private theorem aligned_return (g : EulerianSphere.Geometry R) (m : ℕ) (f : Face m)
    {e : R.D ≃ (expanded m f).D} (h : Aligned R (expanded m f) e) :
    Returns R m := by
  obtain ⟨v,hv⟩ := RotationMatch.vertices R _ g (geometry m f) h
  constructor
  · have one := ear_descent _ _ (spherical m) {f} (large m)
    have equal : Fintype.card (r m).toRotationSystem.D = Fintype.card (base m).D :=
      Nat.add_right_cancel ((darts _ (EulerianSphere.ofSimple _ (spherical m))).trans
        (darts _ (base_geometry m)).symm)
    rw [Fintype.card_congr e]
    simpa only [Finset.card_singleton,mul_one,equal] using one
  · let i := (old m f).trans v.symm.toEmbedding
    have primal (a b : Carrier m f) : (rotationPrimalGraph (expanded m f)).Adj a b ↔
        (graph (G m) (r m) {f}).Adj a b := by
      constructor
      · rintro ⟨d,rfl,rfl⟩
        exact d.adj
      · intro adj
        exact ⟨⟨(a,b),adj⟩,rfl,rfl⟩
    have link (x y : B m) : (rotationPrimalGraph R).Adj (i x) (i y) ↔ (G m).Adj x y := by
      change (rotationPrimalGraph R).Adj (v.symm (old m f x)) (v.symm (old m f y)) ↔ _
      rw [RotationMatch.adjacent R _ h hv,v.apply_symm_apply,v.apply_symm_apply,primal]
      exact StellationRecognition.old_adj (G m) (r m)
    refine ⟨⟨i,fun {x y} => link x y⟩,?_⟩
    intro C
    obtain ⟨B',keep⟩ := lift _ _ (spherical m) {f} C
    let field : (rotationPrimalGraph (expanded m f)).Coloring Color :=
      .mk B' (by rintro _ _ ⟨d,rfl,rfl⟩; exact B'.valid d.adj)
    obtain ⟨out,read⟩ := transfer R _ g h field
    refine ⟨out,?_⟩
    intro x
    change out (v.symm (old m f x)) = C x
    obtain ⟨d,hd⟩ := EulerianSphere.vertex_surjective R g (v.symm (old m f x))
    rw [← hd,read,← hv,hd,v.apply_symm_apply]
    exact keep x

/-- Recognition returns a six-dart reduction and one induced embedding of
the base graph, common to all complete colourings of the smaller sphere. -/
theorem reduce (g : EulerianSphere.Geometry R) (test : matchesInput R = true) :
    EulerianSphere.Geometry (base (index A)) ∧ Returns R (index A) := by
  refine ⟨base_geometry _,?_⟩
  obtain ⟨f,⟨d,hd⟩|⟨d,hd⟩⟩ := of_decide_eq_true test
  · obtain ⟨e,h,_⟩ := (exact_root R _ g (geometry _ f) d).mp hd
    exact aligned_return R g _ f h
  · obtain ⟨e,h,_⟩ := (exact_root _ _ (reflected R g) (geometry _ f) d).mp hd
    exact aligned_return _ (reflected R g) _ f h

theorem colourable (g : EulerianSphere.Geometry R) (test : matchesInput R = true) :
    Nonempty ((rotationPrimalGraph R).Coloring Color) := by
  obtain ⟨_,_,i,back⟩ := reduce R g test
  obtain ⟨_,h⟩ := model_spec sites (index A + 2)
  obtain ⟨C⟩ := witness h rfl
  exact ⟨(back C).choose⟩

end
end FourColor.HingeCylinder.OneEar
