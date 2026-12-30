import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor

/-!
# Anchored isolation is a coloring problem at a fixed input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y V K A : Type*} {R : Y → Y → Prop} {e : Y → V} {F : K → Finset V}

/-- Equality of an output index can identify different centers only when
neither center is a solution for the other. -/
def Proper (R : Y → Y → Prop) (f : Y → K) :=
  ∀ y z, R y z → f y = f z → y = z

def Clique (R : Y → Y → Prop) (S : Finset Y) :=
  ∀ y ∈ S, ∀ z ∈ S, R y z

def modelsAt (R : Y → Y → Prop) (e : Y → V) (y : Y) (v : V) :=
  ∃ z, R y z ∧ e z = v

def Anchors (R : Y → Y → Prop) (e : Y → V) (F : K → Finset V) :=
  ∀ y, ∃ k, e y ∈ F k ∧ Isolation.Success (modelsAt R e y) F k

theorem Anchors.colors (h : Anchors R e F) (hr : ∀ y, R y y)
    (he : Function.Injective e) : ∃ f : Y → K, Proper R f := by
  choose f hf ho using h
  refine ⟨f,fun y z hy hz => he ?_⟩
  have ha := ho y
  exact ha.unique ⟨⟨y,hr y,rfl⟩,hf y⟩ ⟨⟨z,hy,rfl⟩,hz.symm ▸ hf z⟩

theorem Proper.anchors [Fintype Y] {f : Y → K} (h : Proper R f) (hr : ∀ y, R y y)
    (he : Function.Injective e) : ∃ F : K → Finset V, Anchors R e F := by
  let F (k : K) := (univ.filter (fun y => f y = k)).image e
  have hm (y) : e y ∈ F (f y) := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine ⟨F,fun y => ⟨f y,hm y,e y,⟨⟨y,hr y,rfl⟩,hm y⟩,?_⟩⟩
  rintro _ ⟨⟨z,hz,rfl⟩,ht⟩
  obtain ⟨w,hw,he'⟩ := mem_image.mp ht
  have := he he'
  subst w
  exact congrArg e (h y z hz (mem_filter.mp hw).2.symm).symm

theorem colors_iff [Fintype Y] (hr : ∀ y, R y y) (he : Function.Injective e) :
    (∃ F : K → Finset V, Anchors R e F) ↔ ∃ f : Y → K, Proper R f := by
  exact ⟨fun ⟨_,h⟩ => h.colors hr he,fun ⟨_,h⟩ => h.anchors hr he⟩

theorem Proper.lower [Fintype K] {f : Y → K} (h : Proper R f)
    {S : Finset Y} (hc : Clique R S) : S.card ≤ Fintype.card K := by
  have hi : Function.Injective (fun y : S => f y.val) :=
    fun y z he => Subtype.ext (h _ _ (hc _ y.property _ z.property) he)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hi

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
