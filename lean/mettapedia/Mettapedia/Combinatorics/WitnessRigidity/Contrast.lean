import Mettapedia.Combinatorics.WitnessRigidity.Priced

/-!
# Distinguishing positive inputs from the forbidden side of a promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contrast
open Finset
open scoped Classical

noncomputable section

variable {X Q D : Type*} {R : X → Q → Prop} {P U : X → Prop}
variable {S T : Finset Q} {x z : X} {q : Q}

/-- A query can serve a pair exactly when it distinguishes its two members. -/
def separates (P U : X → Prop) (R : X → Q → Prop) (q : Q) (p : X × X) :=
  P p.1 ∧ ¬U p.2 ∧ ¬(R p.1 q ↔ R p.2 q)

def keeps (P U : X → Prop) (R : X → Q → Prop) :=
  Priced.Covers (separates P U R) (fun _ _ => (0 : ℕ))

def privatePairs (P U : X → Prop) (R : X → Q → Prop) :=
  Priced.Private (separates P U R) (fun _ _ => (0 : ℕ))

theorem keeps_iff : keeps P U R S T ↔
    ∀ x z, P x → ¬U z → (∀ t ∈ T, R x t ↔ R z t) → ∀ q ∈ S, R x q ↔ R z q := by
  constructor
  · intro h x z hp hu he q hq
    by_contra hn
    obtain ⟨t,ht,⟨_,_,hd⟩,_⟩ := h q hq (x,z) ⟨hp,hu,hn⟩
    exact hd (he t ht)
  · rintro h q hq ⟨x,z⟩ ⟨hp,hu,he⟩
    have hh : ¬∀ t ∈ T, R x t ↔ R z t := fun ht => he (h x z hp hu ht q hq)
    push Not at hh
    obtain ⟨t,ht,hne⟩ := hh
    exact ⟨t,ht,⟨hp,hu,show ¬(R x t ↔ R z t) by tauto⟩,le_rfl⟩

theorem private_iff : privatePairs P U R T ↔
    ∀ q ∈ T, ∃ x z, P x ∧ ¬U z ∧ ¬(R x q ↔ R z q) ∧
      ∀ t ∈ T, t ≠ q → (R x t ↔ R z t) := by
  constructor
  · intro h q hq
    obtain ⟨⟨x,z⟩,⟨hp,hu,he⟩,hr⟩ := h q hq
    refine ⟨x,z,hp,hu,he,?_⟩
    intro t ht hn
    by_contra hh
    exact hn (hr t ht ⟨hp,hu,hh⟩ le_rfl)
  · intro h q hq
    obtain ⟨x,z,hp,hu,he,hr⟩ := h q hq
    refine ⟨(x,z),⟨hp,hu,he⟩,?_⟩
    rintro t ht ⟨_,_,hh⟩ _
    by_contra hn
    exact hh (hr t ht hn)

theorem minimum (P U : X → Prop) (R : X → Q → Prop) (S : Finset Q) :
    ∃ T ⊆ S, keeps P U R S T ∧ privatePairs P U R T ∧
      ∀ V ⊆ S, keeps P U R S V → T.card ≤ V.card := by
  let B := S.powerset.filter (keeps P U R S)
  have he : S ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    Priced.Covers.of_subset Subset.rfl⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image B Finset.card ⟨S,he⟩
  obtain ⟨hs,hk⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hs
  have hmin (V) (hv : V ⊆ S) (h : keeps P U R S V) :=
    hm V (mem_filter.mpr ⟨mem_powerset.mpr hv,h⟩)
  refine ⟨T,hs,hk,?_,hmin⟩
  apply (Priced.private_cover_iff hs hk).mpr
  intro V hv h
  exact (eq_of_subset_of_card_le hv (hmin _ (hv.trans hs) h)).symm.subset

def core (P U : X → Prop) (R : X → Q → Prop) (S : Finset Q) :=
  (minimum P U R S).choose

theorem spec (P U : X → Prop) (R : X → Q → Prop) (S : Finset Q) :
    core P U R S ⊆ S ∧ keeps P U R S (core P U R S) ∧
    privatePairs P U R (core P U R S) ∧
    ∀ V ⊆ S, keeps P U R S V → (core P U R S).card ≤ V.card :=
  (minimum P U R S).choose_spec

/-- Each private pair forces an independent distinction. This even permits
complemented copies of tests, or any other relabeling preserving differences. -/
theorem profiles (f : Q → D)
    (hf : ∀ i j, f i = f j → ∀ p, separates P U R i p → separates P U R j p) :
    (core P U R S).card ≤ (S.image f).card := by
  obtain ⟨hs,_,h,_⟩ := spec P U R S
  apply card_le_card_of_injOn f (fun _ hi => mem_image_of_mem f (hs hi))
  intro i hi j hj he
  obtain ⟨p,hp,hu⟩ := h j hj
  exact hu i hi (hf j i he.symm p hp) le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Contrast
