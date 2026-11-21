import MettapediaFourColor.CoreTriangleCapGeometry

/-!
# A source triangle supplies the joint interior budget of its actual caps

The two exclusive induced interiors are disjoint source vertex sets.
Their degree-five vertices inject into the old off-core odd set, omitting
both degree-five seam vertices. An old budget of seventeen therefore pays
at most fifteen interior pentagons jointly. The geometric cap lower bound
then admits both actual caps within the twelve-odd continuation budget.
-/
namespace FourColor.CoreTriangleJointBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open CoreTriangleCapGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)
  {left right : Finset V} (split : Split G Finset.univ left right)
  (core a b : V) (shared : left ∩ right = {core,a,b})

def inside (left right : Finset V) : Finset V :=
  (left \ right).filter (fun v => G.degree v = 5)

include shared in
theorem outside_seam (v : V) (member : v ∈ inside G left right) :
    v ≠ core ∧ v ≠ a ∧ v ≠ b := by
  have exclusive := Finset.mem_sdiff.mp (Finset.mem_filter.mp member).1
  have outside : v ∉ ({core,a,b} : Finset V) := by
    intro seam
    exact exclusive.2 (Finset.mem_inter.mp (shared.symm ▸ seam)).2
  simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using outside

variable (outer : (G.induce (left : Set V)).Dart)
local notation "S" => cap G rotation left outer
local notation "C" => seamVertex core a b shared core (by simp)
local notation "A" => seamVertex core a b shared a (by simp)
local notation "B" => seamVertex core a b shared b (by simp)

include split in
theorem image_fives :
    (NativeTriangleInteriorCurvature.interiorFives (cap G rotation left outer) C A B).image
      Subtype.val = inside G left right := by
  ext v
  constructor
  · rintro member
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨notCore,notA,notB,five⟩ := (Finset.mem_filter.mp hw).2
    have outside := exclusive core a b shared w notCore notA notB
    have retained := CoreCliqueShore.degree G split w outside
    have degree : G.degree w.val = 5 := by
      have native := native_degree G rotation outer w
      rw [five] at native
      exact retained.symm.trans native.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨w.2,outside⟩,degree⟩
  · intro member
    obtain ⟨notCore,notA,notB⟩ := outside_seam G core a b shared v member
    obtain ⟨kept,five⟩ := Finset.mem_filter.mp member
    obtain ⟨leftMember,rightAbsent⟩ := Finset.mem_sdiff.mp kept
    let w : ↥(left : Set V) := ⟨v,leftMember⟩
    have degree : degree (cap G rotation left outer) w = 5 := by
      rw [native_degree,CoreCliqueShore.degree G split w rightAbsent]
      exact five
    refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,degree⟩,rfl⟩
    · exact fun same => notCore (congrArg Subtype.val same)
    · exact fun same => notA (congrArg Subtype.val same)
    · exact fun same => notB (congrArg Subtype.val same)

include split in
theorem count_fives :
    (NativeTriangleInteriorCurvature.interiorFives (cap G rotation left outer) C A B).card =
      (inside G left right).card := by
  rw [← image_fives G rotation split core a b shared outer,
    Finset.card_image_of_injective _ Subtype.val_injective]

include shared in
theorem joint (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (aFive : G.degree a = 5) (bFive : G.degree b = 5) :
    (inside G left right).card + (inside G right left).card + 2 ≤
      (NativeCoreParity.oddOutside rotation.toRotationSystem core).card := by
  let odd := NativeCoreParity.oddOutside rotation.toRotationSystem core
  have reverseShared : right ∩ left = {core,a,b} := (Finset.inter_comm right left).trans shared
  have subset (s t : Finset V) (same : s ∩ t = {core,a,b}) :
      inside G s t ⊆ (odd.erase a).erase b := by
    intro v member
    obtain ⟨nc,na,nb⟩ := outside_seam G core a b same v member
    have five := (Finset.mem_filter.mp member).2
    refine Finset.mem_erase.mpr ⟨nb,Finset.mem_erase.mpr ⟨na,?_⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,nc,?_⟩
    rw [EulerianSimpleColouring.degree,five]
    decide
  have disjoint : Disjoint (inside G left right) (inside G right left) := by
    apply Finset.disjoint_left.mpr
    intro v hl hr
    have l := Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1
    have r := Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1
    exact l.2 r.1
  have bound := Finset.card_le_card (Finset.union_subset
    (subset left right shared) (subset right left reverseShared))
  rw [Finset.card_union_of_disjoint disjoint] at bound
  have ma : a ∈ odd := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,notA.symm,?_⟩
    rw [EulerianSimpleColouring.degree,aFive]
    decide
  have mb : b ∈ odd.erase a := by
    refine Finset.mem_erase.mpr ⟨different.symm,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,notB.symm,?_⟩⟩
    rw [EulerianSimpleColouring.degree,bFive]
    decide
  have first := Finset.card_erase_add_one ma
  have second := Finset.card_erase_add_one mb
  dsimp only [odd] at bound first second
  omega

include split shared in
theorem cap_budget (sphere : SphericalSixStarSupply.Sphere G rotation)
    (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (aFive : G.degree a = 5) (bFive : G.degree b = 5)
    (budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 17) :
    (NativeCoreParity.oddOutside (cap G rotation left outer) C).card ≤ 12 := by
  let reversed := CliqueShoreGeometry.reverse_split G split
  have reverseShared : right ∩ left = {core,a,b} := (Finset.inter_comm right left).trans shared
  let otherOuter := Classical.choice (SphericalCliqueSeparators.shore_dart G reversed
    (SphericalTriangleCuts.two_neighbours G rotation sphere))
  have lower := CoreTriangleCapGeometry.five_inside G rotation sphere reversed core a b
    reverseShared otherOuter notA notB different degrees
  rw [count_fives G rotation reversed core a b reverseShared otherOuter] at lower
  have joint := joint G rotation core a b shared notA notB different aFive bFive
  have count := NativeTriangleInteriorCurvature.odd_bound (S) C A B
    (interior_degrees G rotation split core a b shared outer degrees)
  rw [count_fives G rotation split core a b shared outer] at count
  omega

end
end FourColor.CoreTriangleJointBudget
