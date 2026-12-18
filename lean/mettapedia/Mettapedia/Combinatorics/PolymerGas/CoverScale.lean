import Mettapedia.Combinatorics.PolymerGas.CoverEstimate

/-!
# Connected covering numbers under a change of scale

A footprint is covered by a connected family of patches. The cost counts
patches, allowing additional patches between distant parts of a support.
A short walk estimate on the images of the patches implies a global bound
with a gain inversely proportional to the walk length. Projection can be
set-valued to include enlarged read neighborhoods.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas

variable {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]
  (B : I → Finset X)

/-- One finite connected family suffices to cover all sites. -/
def CoversAll : Prop :=
  ∃ U ∈ connectedPlaquettes B, ∀ x, x ∈ U.biUnion B

/-- Least size of a connected cover. The theorems using the minimum
require that a cover exists. -/
def coverSize (S : Finset X) : ℕ :=
  sInf {n | ∃ U ∈ connectedPlaquettes B, S ⊆ U.biUnion B ∧ U.card = n}

theorem coverSize_le {S : Finset X} {U : Finset I}
    (hu : U ∈ connectedPlaquettes B) (h : S ⊆ U.biUnion B) :
    coverSize B S ≤ U.card :=
  Nat.sInf_le ⟨U, hu, h, rfl⟩

private theorem joined_cover {S T : Finset X} {U V : Finset I}
    (hu : U ∈ connectedPlaquettes B) (hv : V ∈ connectedPlaquettes B)
    (hs : S ⊆ U.biUnion B) (ht : T ⊆ V.biUnion B) (h : ¬Disjoint S T) :
    U ∪ V ∈ connectedPlaquettes B := by
  obtain ⟨x, hxs, hxt⟩ := not_disjoint_iff.mp h
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hs hxs)
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp (ht hxt)
  have hc : U ∪ V ∈ connectedPlaquettes B := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coe_union]
    have h₁ := (mem_filter.mp hu).2.preconnected
    have h₂ := (mem_filter.mp hv).2.preconnected
    by_cases hij : i = j
    · subst j
      exact SimpleGraph.induce_union_connected h₁ h₂ ⟨i, hi, hj⟩
    · exact SimpleGraph.connected_induce_union h₁ h₂ hi hj
        ⟨hij, not_disjoint_iff.mpr ⟨x, hxi, hxj⟩⟩
  exact hc

/-- Patch covers of sets with one common point join without additional cost. -/
theorem join_covers {K : Type*} (S : K → Finset X) {s : Finset K}
    (hne : s.Nonempty) {x : X} (hx : ∀ i ∈ s, x ∈ S i)
    {n : ℕ} (h : ∀ i ∈ s, ∃ U ∈ connectedPlaquettes B, S i ⊆ U.biUnion B ∧ U.card ≤ n) :
    ∃ U ∈ connectedPlaquettes B, s.biUnion S ⊆ U.biUnion B ∧ U.card ≤ s.card * n := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    obtain ⟨U, hu, hs, hn⟩ := h i (mem_insert_self _ _)
    by_cases hne' : s.Nonempty
    · obtain ⟨V, hv, ht, hm⟩ := ih hne'
        (fun j hj => hx j (mem_insert_of_mem hj))
        (fun j hj => h j (mem_insert_of_mem hj))
      have hjoin : ¬Disjoint (S i) (s.biUnion S) := by
        obtain ⟨j, hj⟩ := hne'
        exact not_disjoint_iff.mpr ⟨x, hx i (mem_insert_self _ _),
          mem_biUnion.mpr ⟨j, hj, hx j (mem_insert_of_mem hj)⟩⟩
      refine ⟨U ∪ V, joined_cover B hu hv hs ht hjoin, ?_, ?_⟩
      · rw [biUnion_insert, union_biUnion]
        exact union_subset_union hs ht
      · rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
        exact (card_union_le _ _).trans (Nat.add_le_add hn hm)
    · rw [not_nonempty_iff_eq_empty.mp hne']
      exact ⟨U, hu, by simpa using hs, by simpa using hn⟩

namespace CoversAll

variable {B} (hb : CoversAll B)
include hb

theorem attained (S : Finset X) :
    ∃ U ∈ connectedPlaquettes B, S ⊆ U.biUnion B ∧ U.card = coverSize B S := by
  obtain ⟨U, hu, h⟩ := hb
  exact Nat.sInf_mem (s := {n | ∃ U ∈ connectedPlaquettes B, S ⊆ U.biUnion B ∧ U.card = n})
    ⟨U.card, U, hu, fun x _ => h x, rfl⟩

theorem mono {S T : Finset X} (h : S ⊆ T) : coverSize B S ≤ coverSize B T := by
  obtain ⟨U, hu, hi, he⟩ := hb.attained T
  exact (coverSize_le B hu (h.trans hi)).trans_eq he

theorem card_le {m : ℕ} (hm : ∀ i, (B i).card ≤ m) (S : Finset X) :
    S.card ≤ coverSize B S * m := by
  obtain ⟨U, hu, hi, he⟩ := hb.attained S
  rw [← he]
  exact (card_le_card hi).trans (card_biUnion_le_card_mul U B m fun i _ => hm i)

theorem union_le {S T : Finset X} (h : ¬Disjoint S T) :
    coverSize B (S ∪ T) ≤ coverSize B S + coverSize B T := by
  obtain ⟨U, hu, hs, he⟩ := hb.attained S
  obtain ⟨V, hv, ht, hf⟩ := hb.attained T
  have hc := joined_cover B hu hv hs ht h
  rw [← he, ← hf]
  exact (coverSize_le B hc (by rw [union_biUnion]; exact union_subset_union hs ht)).trans
    (card_union_le _ _)

theorem exp_weight {a : ℝ} (ha : 0 ≤ a) (S T : Finset X) (h : ¬Disjoint S T) :
    Real.exp (a * coverSize B (S ∪ T)) ≤
      Real.exp (a * coverSize B S) * Real.exp (a * coverSize B T) := by
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hb.union_le h) ha)

/-- A minimum cover admits a walk visiting every patch, regardless of
the number of times it crosses a periodic boundary. -/
theorem tour (S : Finset X) :
    ∃ i, ∃ p : (plaquetteGraph B).Walk i i,
      S ⊆ p.support.toFinset.biUnion B ∧ p.length ≤ 2 * (coverSize B S - 1) := by
  obtain ⟨U, hu, hi, he⟩ := hb.attained S
  have hc := (mem_filter.mp hu).2
  obtain ⟨i⟩ := hc.nonempty
  obtain ⟨p, hp, hl⟩ := ConnectedCount.Connected.exists_closedWalk_cover_length_le hc i
  let f := (SimpleGraph.Embedding.induce (G := plaquetteGraph B) (U : Set I)).toHom
  refine ⟨f i, p.map f, hi.trans (biUnion_subset_biUnion_of_subset_left B ?_), ?_⟩
  · intro j hj
    rw [List.mem_toFinset, SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨⟨j, hj⟩, hp _, rfl⟩
  · rw [SimpleGraph.Walk.length_map, ← he]
    exact hl.trans (by rw [show Fintype.card (U : Set I) = U.card from Fintype.card_coe U])

end CoversAll

variable {J Y : Type*} [Fintype J] [DecidableEq J] [DecidableEq Y]
    {D : J → Finset Y} {b m : ℕ}

namespace CoversAll

omit [Fintype I] [DecidableEq X] in
theorem walk_cost {G : SimpleGraph I} {f : I → Finset Y} (cost : Finset Y → ℕ)
    (hu : ∀ S T, ¬Disjoint S T → cost (S ∪ T) ≤ cost S + cost T)
    (hne : ∀ i, (f i).Nonempty) (hb : 0 < b)
    (hshort : ∀ {i j} (p : G.Walk i j), p.length ≤ b →
      cost (p.support.toFinset.biUnion f) ≤ m)
    {i j} (p : G.Walk i j) :
    b * cost (p.support.toFinset.biUnion f) ≤ (b + p.length) * m := by
  induction hn : p.length using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases h : p.length ≤ b
    · exact (Nat.mul_le_mul_left b (hshort p h)).trans
        (Nat.mul_le_mul_right m (Nat.le_add_right b n))
    have ht := hshort (p.take b) (by rw [SimpleGraph.Walk.take_length]; exact inf_le_left)
    have hl : (p.drop b).length < n := by rw [SimpleGraph.Walk.drop_length]; omega
    have htail := ih _ hl (p.drop b) rfl
    have hsplit : p.support.toFinset.biUnion f =
        (p.take b).support.toFinset.biUnion f ∪ (p.drop b).support.toFinset.biUnion f := by
      rw [← union_biUnion]
      congr 1
      ext k
      simp only [mem_union, List.mem_toFinset, ← SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.append_take_drop_eq]
    have hmeet : ¬Disjoint ((p.take b).support.toFinset.biUnion f)
        ((p.drop b).support.toFinset.biUnion f) := by
      obtain ⟨y, hy⟩ := hne (p.getVert b)
      exact not_disjoint_iff.mpr ⟨y,
        mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr (p.take b).end_mem_support, hy⟩,
        mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr (p.drop b).start_mem_support, hy⟩⟩
    rw [hsplit]
    apply (Nat.mul_le_mul_left b (hu _ _ hmeet)).trans
    rw [Nat.mul_add, Nat.add_mul]
    rw [SimpleGraph.Walk.drop_length, Nat.add_sub_of_le (le_of_not_ge h), hn] at htail
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) htail

variable (hd : CoversAll D)
include hd
variable {B} (hc : CoversAll B)
include hc in
/-- Cover enlargement at a new scale. The local test involves at most
b edges. All larger walks, including winding walks, use the same test. -/
theorem rescale (f : X → Finset Y) (hne : ∀ i, ((B i).biUnion f).Nonempty) (hb : 0 < b)
    (hshort : ∀ {i j} (p : (plaquetteGraph B).Walk i j), p.length ≤ b →
      coverSize D (p.support.toFinset.biUnion (fun i => (B i).biUnion f)) ≤ m)
    (S : Finset X) :
    b * coverSize D (S.biUnion f) ≤ (b + 2 * (coverSize B S - 1)) * m := by
  obtain ⟨i, p, hs, hl⟩ := hc.tour S
  refine le_trans (Nat.mul_le_mul_left _ (hd.mono (biUnion_subset_biUnion_of_subset_left f hs))) ?_
  rw [biUnion_biUnion]
  exact (walk_cost (coverSize D) (fun _ _ => hd.union_le) hne hb hshort p).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left hl b))

end CoversAll

end Mettapedia.Combinatorics.PolymerGas
