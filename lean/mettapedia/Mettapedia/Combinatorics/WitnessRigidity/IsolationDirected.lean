import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.IsolationBasis

/-!
# A directed witness cannot realize two distinct minimal generators
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {X Y K : Type*} [PartialOrder X] {s : Finset X} {d : Y}
variable {F : K → Finset Y} {R : X → Y → Prop}

/-- Any two inputs sharing this certificate admit a common refinement
below them that still accepts the same certificate. -/
def Refines (R : X → Y → Prop) (y : Y) :=
  ∀ x z, R x y → R z y → ∃ u, u ≤ x ∧ u ≤ z ∧ R u y

structure Supported (s : Finset X) (R : X → Y → Prop) (d : Y) : Prop where
  common : ∀ x, R x d
  sound : ∀ x y, y ≠ d → R x y → generates s x
  refines : ∀ y, y ≠ d → Refines R y

def Determines (s : Finset X) (R : X → Y → Prop) (F : K → Finset Y) :=
  ∃ yes : K → Prop, ∀ x k, Success (R x) F k → (yes k ↔ ¬ generates s x)

theorem Supported.separate (h : Supported s R d) (a b : ↥(basis s)) (y : Y)
    (hy : y ≠ d) (ha : R a.val y) (hb : R b.val y) : a = b := by
  obtain ⟨u,h₁,h₂,hu⟩ := h.refines y hy a.val b.val ha hb
  have he := h.sound u y hy hu
  exact Subtype.ext ((basis_forced a.property he h₁).symm.trans (basis_forced b.property he h₂))

theorem Supported.alone (h : Supported s R d) {x : X} (hx : ¬ generates s x) :
    Alone (R x) d := by
  intro y
  refine ⟨fun hy => ?_,fun he => he.symm ▸ h.common x⟩
  exact Classical.byContradiction fun hn => hx (h.sound x y hn hy)

theorem Supported.extra (h : Supported s R d) (hp : ∃ x, ¬ generates s x)
    (hf : Determines s R F) (x : X) (hx : generates s x) (j : K) (hj : d ∈ F j) :
    ∃ y ∈ F j, y ≠ d ∧ R x y := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨yes,hy⟩ := hf
  by_contra hn
  have he := (hy u j ((alone_success (h.alone hu) F j).mpr hj)).mpr hu
  exact (hy x j ((shared_success (h.common x) hj).mpr hn)).mp he hx

theorem Supported.spans (h : Supported s R d) (hp : ∃ x, ¬ generates s x)
    (hf : Determines s R F) :
    ∃ g : Y → Option ↥(basis s), Spans g F d := by
  obtain ⟨g,hg⟩ := partial_map (p := fun a : ↥(basis s) => fun y => y ≠ d ∧ R a.val y)
    (fun a b y ha hb => h.separate a b y ha.1 ha.2 hb.2)
  refine ⟨g,fun j hj a => ?_⟩
  obtain ⟨y,hy,hn,he⟩ := h.extra hp hf a.val
    ⟨_,basis_subset s a.property,le_rfl⟩ j hj
  exact ⟨y,hy,hn,(hg a y).mpr ⟨hn,he⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
