import Mettapedia.Combinatorics.WitnessRigidity.ProfileCubic
import Mettapedia.Combinatorics.WitnessRigidity.ProfilePropagation

/-!
# Local incidence of nonbacktracking paths

Once the word of edge labels and the position of a root are fixed,
there is at most one start. For a subdividing vertex we may charge
the visit to its endpoint of parity zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Finset DynamicCover Sum
open scoped Classical

def nextWords (i : Colour) : ℕ → Finset (List Colour)
  | 0 => {[]}
  | m+1 => (univ.erase i).biUnion fun j => (nextWords j m).image (j :: ·)

def words (m : ℕ) := univ.biUnion fun i => nextWords i m

theorem mem_nextWords {m : ℕ} {l : List Colour} {i : Colour} :
    l ∈ nextWords i m ↔ l.length = m ∧ Reduced (i :: l) := by
  induction m generalizing l i with
  | zero => simp [nextWords]; rintro rfl; exact .singleton _
  | succ m ih =>
    cases l with
    | nil => simp [nextWords]
    | cons j l =>
      simp only [nextWords, mem_biUnion, mem_image, mem_erase, mem_univ, and_true,
        List.cons.injEq, ih, List.length_cons, Nat.succ.injEq, Reduced, List.isChain_cons_cons]
      grind

theorem mem_words {m : ℕ} {l : List Colour} :
    l ∈ words m ↔ l.length = m ∧ Reduced l := by
  simp only [words, mem_biUnion, mem_univ, true_and, mem_nextWords, reduced_cons]
  refine ⟨fun ⟨_, len, _, r⟩ => ⟨len, r⟩, ?_⟩
  rintro ⟨len, r⟩
  cases l with
  | nil => exact ⟨0, len, id, r⟩
  | cons i l => exact ⟨shade i true, len, (shade_range _ _).mpr ⟨_, rfl⟩, r⟩

theorem nextWords_card (i : Colour) (m : ℕ) : (nextWords i m).card ≤ 2^m := by
  induction m generalizing i with
  | zero => simp [nextWords]
  | succ m ih =>
    rw [nextWords]
    apply card_biUnion_le.trans
    simpa [card_erase_of_mem, pow_succ'] using sum_le_sum (s := univ.erase i)
      (fun j _ => (card_image_le (f := (j :: ·))).trans (ih j))

theorem words_card (m : ℕ) : (words m).card ≤ 3 * 2^m := by
  unfold words
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => nextWords_card i m)

theorem hits_sub {A : Type*} [Fintype A] {p q : A → Prop} (h : ∀ a, p a → q a) :
    hits p ≤ hits q :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

theorem hits_union {A : Type*} [Fintype A] (p q : A → Prop) :
    hits (fun a => p a ∨ q a) ≤ hits p + hits q := by
  simp only [hits_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  split_ifs <;> first | omega | tauto

namespace Tree
variable {R : Type*} {n : ℕ} (T : Tree R n) [Fintype R]

theorem node_count (y : Root R) (l : List Colour) :
    hits (fun x => y ∈ T.nodes x l) ≤ l.length+1 := by
  induction l with
  | nil =>
    apply hits_subsingleton
    simp [nodes]
  | cons i l ih =>
    let e : Root R ≃ Root R := (T.hop_inv i).toPerm
    have h := hits_union (fun x => y = x) (fun x => y ∈ T.nodes (e x) l)
    rw [hits_perm (fun x => y ∈ T.nodes x l) e] at h
    have one := hits_subsingleton (fun x => y = x) (fun a b ha hb => ha.symm.trans hb)
    simp only [nodes, List.mem_cons, List.length_cons]
    exact h.trans (by omega)

theorem site_count (v : Site R) (l : List Colour) :
    hits (fun x => v ∈ T.walk x l) ≤ l.length+1 := by
  cases v with
  | inl y => simpa only [root_mem] using T.node_count y l
  | inr b =>
    apply le_trans _ (T.node_count (T.base b false) l)
    exact hits_sub fun x h => T.both_nodes (T.edge_mem.mp h) false

def route (m : ℕ) (i : ↥(words m) × Root R) := T.walk i.2 i.1.val

theorem degree (m : ℕ) (v : Site R) :
    (univ.filter fun i => v ∈ T.route m i).card ≤ 3 * 2^m * (m+1) := by
  let p := fun i : ↥(words m) × Root R => v ∈ T.route m i
  have eq : (univ.filter fun i => v ∈ T.route m i).card = hits p := by
    unfold hits p
    congr
  rw [eq, hits_sum, Fintype.sum_prod_type]
  have c (w : ↥(words m)) : hits (fun x => v ∈ T.walk x w.val) ≤ m+1 := by
    simpa only [(mem_words.mp w.property).1] using T.site_count v w.val
  change (∑ w : ↥(words m), ∑ x, @ite ℕ (v ∈ T.walk x w.val) (Classical.propDecidable _) 1 0) ≤ _
  simp only [← hits_sum]
  apply (sum_le_sum (s := univ) (fun w _ => c w)).trans
  simpa using Nat.mul_le_mul_right (m+1) (words_card m)

theorem abundance {m : ℕ} (le : m ≤ n) {r : ℝ} (hr : 0 < r)
    (test : (↑(3 * 2^m * (m+1) : ℕ) : ℝ) * (3 * (2/3 : ℝ)^(2*m+1)) ≤
      (1-r) * r^(2*m)) :
    (3*r)^Fintype.card (Site R) ≤ (hits ((paths (T.route m)).Avoid univ) : ℝ) := by
  refine path_count (m := 2*m) (d := 3 * 2^m * (m+1)) (T.route m) hr test ?_ ?_ ?_
  · rintro ⟨⟨w, hw⟩, x⟩
    simp only [route, walk_length, (mem_words.mp hw).1]
  · rintro ⟨⟨w, hw⟩, x⟩
    obtain ⟨len, red⟩ := mem_words.mp hw
    exact (T.simple red (len.le.trans le) x).2
  · intro v
    convert T.degree m v using 3

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Profile
