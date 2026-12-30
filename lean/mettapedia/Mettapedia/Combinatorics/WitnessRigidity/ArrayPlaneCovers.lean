import Mettapedia.Combinatorics.WitnessRigidity.NibbleAbundance

/-!
# Completing a matching to an edge cover of prescribed size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable [Fintype V] [Fintype E]

def Covers (H : E → Finset V) (R : Finset E) :=
  ∀ v, ∃ e ∈ R, v ∈ H e

def covers (H : E → Finset V) (m : ℕ) :=
  univ.filter (fun R : Finset E => Covers H R ∧ R.card = m)

omit [Fintype V] in
@[simp] theorem covers_mem : R ∈ covers H m ↔ Covers H R ∧ R.card = m := by
  simp [covers]

theorem complete (g : Regular H k D δ) (hr : Matching H R)
    (hm : R.card + (Fintype.card V - R.card*k) ≤ m) (hm' : m ≤ Fintype.card E) :
    ∃ B ∈ covers H m, R ⊆ B := by
  have he (v : V) : ∃ e, v ∈ H e := by
    have hh := (g.degree v).symm ▸ g.pos
    obtain ⟨e,he⟩ := card_pos.mp (by exact_mod_cast hh : 0 < (star H v).card)
    exact ⟨e,star_mem.mp he⟩
  choose f hf using he
  let T := univ \ R.biUnion H
  have ht : T.card = Fintype.card V - R.card*k := by
    have hd : (R : Set E).PairwiseDisjoint H := fun _ hx _ hy => hr _ hx _ hy
    simp [T,card_sdiff_of_subset (subset_univ _),card_biUnion hd,g.width]
  have hc : (R ∪ T.image f).card ≤ m := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (le_refl _) card_image_le).trans
    rwa [ht]
  obtain ⟨B,hB,_,hb⟩ := exists_subsuperset_card_eq (subset_univ _) hc (by simpa)
  refine ⟨B,covers_mem.mpr ⟨?_,hb⟩,subset_union_left.trans hB⟩
  intro v
  by_cases hv : v ∈ R.biUnion H
  · obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    exact ⟨e,hB (mem_union_left _ he),hv⟩
  have hn : v ∈ T := mem_sdiff.mpr ⟨mem_univ _,hv⟩
  exact ⟨f v,hB (mem_union_right _ (mem_image_of_mem f hn)),hf v⟩

theorem cover_bound (g : Regular H k D δ)
    (hm : l + (Fintype.card V - l*k) ≤ m) (hm' : m ≤ Fintype.card E) :
    (choices H l).card ≤ (covers H m).card * 2^m := by
  have hh : choices H l ⊆ (covers H m).biUnion powerset := by
    intro R hr
    obtain ⟨hr,he⟩ := choices_mem.mp hr
    obtain ⟨B,hb,hR⟩ := complete g hr (by rwa [he]) hm'
    exact mem_biUnion.mpr ⟨B,hb,mem_powerset.mpr hR⟩
  apply ((card_le_card hh).trans (card_biUnion_le ..)).trans
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := covers H m) fun B hb => show B.powerset.card ≤ 2^m by
      rw [card_powerset,(covers_mem.mp hb).2]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
