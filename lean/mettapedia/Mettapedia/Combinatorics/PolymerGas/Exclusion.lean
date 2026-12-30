import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma

/-!
# Exclusion in a real or complex polymer expansion with prescribed labels

Each component covers a nonempty set of labels and excludes its own
footprint of sites. Distinct components must have disjoint footprints
and the labels must be covered exactly once. Removing one site from an
obstacle either changes nothing or exposes a unique component.

The absolute bound below takes absolute values only on components
reached from the obstacle. The unrestricted sums retain their signs or phases.
This permits extensive cancellations away from the observations.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas

/-- Labels, sites and component types are distinct. A finite list can
also index weights already summed over internal realizations. -/
structure CoverGas (A X C : Type*) (𝕜 : Type := ℝ) where
  pool : Finset C
  tags : C → Finset A
  foot : C → Finset X
  weight : C → 𝕜
  occupied : ∀ c ∈ pool, (tags c).Nonempty

namespace CoverGas

variable {A X C : Type*} {𝕜 : Type} (G : CoverGas A X C 𝕜)

/-- Exact covers avoiding the obstacle, without a positivity requirement. -/
def covers (S : Finset A) (B : Finset X) : Finset (Finset C) :=
  G.pool.powerset.filter fun I =>
    I.biUnion G.tags = S ∧ Disjoint (I.biUnion G.foot) B ∧
    (I : Set C).PairwiseDisjoint G.tags ∧ (I : Set C).PairwiseDisjoint G.foot

def total [CommSemiring 𝕜] (S : Finset A) (B : Finset X) : 𝕜 :=
  ∑ I ∈ G.covers S B, ∏ c ∈ I, G.weight c

/-- Candidates for the component exposed at a site. -/
def contacts (S : Finset A) (B : Finset X) (x : X) : Finset C :=
  G.pool.filter fun c => G.tags c ⊆ S ∧ Disjoint (G.foot c) B ∧ x ∈ G.foot c

variable {S : Finset A} {B : Finset X} {x : X} {I : Finset C} {c : C}

theorem mem_covers :
    I ∈ G.covers S B ↔ I ⊆ G.pool ∧ I.biUnion G.tags = S ∧
      Disjoint (I.biUnion G.foot) B ∧ (I : Set C).PairwiseDisjoint G.tags ∧
      (I : Set C).PairwiseDisjoint G.foot := by
  simp only [covers, mem_filter, mem_powerset]

theorem mem_contacts :
    c ∈ G.contacts S B x ↔ c ∈ G.pool ∧ G.tags c ⊆ S ∧
      Disjoint (G.foot c) B ∧ x ∈ G.foot c :=
  mem_filter

theorem contact_notMem (hc : c ∈ G.contacts S B x)
    (hI : I ∈ G.covers (S \ G.tags c) (B ∪ G.foot c)) : c ∉ I := by
  have hx := (G.mem_contacts.mp hc).2.2.2
  have hd := (disjoint_union_right.mp (G.mem_covers.mp hI).2.2.1).2
  exact fun hi => disjoint_left.mp hd (mem_biUnion.mpr ⟨c, hi, hx⟩) hx

theorem insert_cover (hc : c ∈ G.contacts S B x)
    (hI : I ∈ G.covers (S \ G.tags c) (B ∪ G.foot c)) :
    insert c I ∈ G.covers S B := by
  obtain ⟨hc, ht, hd, _⟩ := G.mem_contacts.mp hc
  obtain ⟨hi, hS, hB, hT, hF⟩ := G.mem_covers.mp hI
  obtain ⟨hb, hf⟩ := disjoint_union_right.mp hB
  have ha : Disjoint (I.biUnion G.tags) (G.tags c) := by
    rw [hS]
    exact sdiff_disjoint
  rw [G.mem_covers, biUnion_insert, hS, biUnion_insert, coe_insert,
    Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
  exact ⟨insert_subset hc hi, union_sdiff_of_subset ht, disjoint_union_left.mpr ⟨hd,hb⟩,
    ⟨hT, fun i h _ => ((disjoint_biUnion_left ..).mp ha i h).symm⟩,
    ⟨hF, fun i h _ => ((disjoint_biUnion_left ..).mp hf i h).symm⟩⟩

theorem erase_cover (hi : I ∈ G.covers S B) (hc : c ∈ I) (hx : x ∈ G.foot c) :
    c ∈ G.contacts S B x ∧ I.erase c ∈ G.covers (S \ G.tags c) (B ∪ G.foot c) := by
  obtain ⟨h, rfl, hd, ht, hf⟩ := G.mem_covers.mp hi
  have htag : G.tags c ⊆ I.biUnion G.tags :=
    fun _ ha => mem_biUnion.mpr ⟨c,hc,ha⟩
  refine ⟨G.mem_contacts.mpr ⟨h hc, htag, (disjoint_biUnion_left ..).mp hd c hc, hx⟩,
    G.mem_covers.mpr ⟨(erase_subset ..).trans h, ?_, ?_, ?_, ?_⟩⟩
  · ext a
    rw [mem_sdiff, mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨i, hi, ha⟩
      obtain ⟨hne, hm⟩ := mem_erase.mp hi
      exact ⟨⟨i,hm,ha⟩, disjoint_left.mp (ht hm hc hne) ha⟩
    · rintro ⟨⟨i, hi, ha⟩, hn⟩
      exact ⟨i, mem_erase.mpr ⟨fun e => hn (e ▸ ha), hi⟩, ha⟩
  · rw [disjoint_biUnion_left]
    intro i hi
    obtain ⟨hne, hm⟩ := mem_erase.mp hi
    exact disjoint_union_right.mpr ⟨(disjoint_biUnion_left ..).mp hd i hm, hf hm hc hne⟩
  · intro i h j k
    exact ht (mem_of_mem_erase h) (mem_of_mem_erase k)
  · intro i h j k
    exact hf (mem_of_mem_erase h) (mem_of_mem_erase k)

theorem occupied_sum [CommSemiring 𝕜] (S : Finset A) (B : Finset X) (x : X) :
    (∑ c ∈ G.contacts S B x, G.weight c * G.total (S \ G.tags c) (B ∪ G.foot c)) =
    ∑ I ∈ G.covers S B with x ∈ I.biUnion G.foot, ∏ c ∈ I, G.weight c := by
  simp only [total, mul_sum]
  rw [sum_sigma' (σ := fun _ => Finset C)]
  refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨c,I⟩ h
    obtain ⟨hc, hi⟩ := mem_sigma.mp h
    apply mem_filter.mpr
    exact ⟨G.insert_cover hc hi, mem_biUnion.mpr
      ⟨c, mem_insert_self .., (G.mem_contacts.mp hc).2.2.2⟩⟩
  · rintro ⟨c,I⟩ h ⟨d,J⟩ k he
    change insert c I = insert d J at he
    obtain ⟨hc, hi⟩ := mem_sigma.mp h
    obtain ⟨hd, hj⟩ := mem_sigma.mp k
    have hu := (G.mem_covers.mp (G.insert_cover hc hi)).2.2.2.2
    have hm : d ∈ insert c I := he.symm ▸ mem_insert_self ..
    have e : c = d := hu.elim (mem_insert_self ..) hm fun hdis =>
      disjoint_left.mp hdis (G.mem_contacts.mp hc).2.2.2 (G.mem_contacts.mp hd).2.2.2
    subst d
    have hei : I = J := by
      simpa only [erase_insert (G.contact_notMem hc hi), erase_insert (G.contact_notMem hd hj)]
        using congrArg (fun t : Finset C => t.erase c) he
    rw [hei]
  · intro I h
    obtain ⟨hi,hx⟩ := mem_filter.mp h
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    exact ⟨⟨c, I.erase c⟩, mem_sigma.mpr (G.erase_cover hi hc hx), insert_erase hc⟩
  · rintro ⟨c,I⟩ h
    obtain ⟨hc, hi⟩ := mem_sigma.mp h
    exact (prod_insert (G.contact_notMem hc hi)).symm

/-- Relax a single site, keeping all other components in the signed sum. -/
theorem exclusion [CommRing 𝕜] (S : Finset A) (B : Finset X) (x : X) :
    G.total S (insert x B) = G.total S B -
      ∑ c ∈ G.contacts S B x, G.weight c * G.total (S \ G.tags c) (B ∪ G.foot c) := by
  have he : G.covers S (insert x B) =
      (G.covers S B).filter (fun I => x ∉ I.biUnion G.foot) := by
    ext I
    rw [G.mem_covers, mem_filter, G.mem_covers, disjoint_insert_right]
    tauto
  rw [G.occupied_sum, eq_sub_iff_add_eq, add_comm]
  unfold total
  rw [he]
  exact sum_filter_add_sum_filter_not _ _ _

/-- The state consists of the uncovered labels, all sites reached so far,
and the accumulated cost. Every new component touches the reached sites.
The unrestricted signed sum at this state is the only boundary data needed. -/
inductive Reached (G : CoverGas A X C 𝕜) (cost : C → ℝ) (start : Finset A) (root : Finset X) :
    Finset A → Finset X → ℝ → Prop where
  | init : Reached G cost start root start root 0
  | step {S Y t c} : Reached G cost start root S Y t → c ∈ G.pool →
      G.tags c ⊆ S → ¬ Disjoint (G.foot c) Y →
      Reached G cost start root (S \ G.tags c) (Y ∪ G.foot c) (t + cost c)

section Estimates

variable [NormedField 𝕜]

/-- A site estimate on activities discounted by their costs. -/
def HitBound (cost : C → ℝ) (ε : ℝ) : Prop :=
  ∀ x : X, (∑ c ∈ G.pool with x ∈ G.foot c,
    ‖G.weight c‖ * Real.exp (-cost c) * Real.exp (ε * (G.foot c).card)) ≤ ε

/-- Only boundary values on connected removals appear. In particular
the cost may be large and of either sign. No iteration through a
disconnected exterior is required. -/
theorem exclusion_bound (start : Finset A) (root : Finset X)
    {cost : C → ℝ} {ε R : ℝ} (hR : 0 ≤ R) (hit : G.HitBound cost ε)
    (leaf : ∀ S Y t, G.Reached cost start root S Y t →
      Real.exp t * ‖G.total S ∅‖ ≤ R) :
    ‖G.total start root‖ ≤ R * Real.exp (ε * root.card) := by
  suffices h : ∀ (S : Finset A) (B Y : Finset X) (t : ℝ), B ⊆ Y →
      G.Reached cost start root S Y t →
      Real.exp t * ‖G.total S B‖ ≤ R * Real.exp (ε * B.card) by
    simpa using h start root root 0 (Subset.rfl) .init
  intro S
  induction S using Finset.strongInductionOn with
  | _ S smaller =>
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro Y t _ hr
      simpa using leaf _ _ _ hr
    | @insert x B hx ih =>
      intro Y t hB hr
      obtain ⟨hxy, hby⟩ := insert_subset_iff.mp hB
      let f (c : C) := ‖G.weight c‖ * Real.exp (-cost c) * Real.exp (ε * (G.foot c).card)
      have hd : (∑ c ∈ G.contacts S B x, f c) ≤ ε := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hit x)
        · intro c hc
          obtain ⟨hp, _, _, h⟩ := G.mem_contacts.mp hc
          exact mem_filter.mpr ⟨hp,h⟩
        · intro c _ _
          unfold f
          positivity
      have per (c : C) (hc : c ∈ G.contacts S B x) :
          Real.exp t * ‖G.weight c * G.total (S \ G.tags c) (B ∪ G.foot c)‖ ≤
            R * Real.exp (ε * B.card) * f c := by
        obtain ⟨hp, hs, hdis, hcx⟩ := G.mem_contacts.mp hc
        have hnext := hr.step hp hs (fun h => disjoint_left.mp h hcx hxy)
        have hchild := smaller _ (sdiff_ssubset hs (G.occupied c hp))
          (B ∪ G.foot c) _ _ (union_subset_union hby Subset.rfl) hnext
        rw [card_union_of_disjoint hdis.symm, Nat.cast_add, mul_add, Real.exp_add (ε * ↑B.card)] at hchild
        rw [norm_mul]
        calc
          _ = ‖G.weight c‖ * Real.exp (-cost c) *
              (Real.exp (t + cost c) * ‖G.total (S \ G.tags c) (B ∪ G.foot c)‖) := by
            rw [show Real.exp t = Real.exp (-cost c) * Real.exp (t + cost c) by rw [← Real.exp_add]; ring_nf]
            ring
          _ ≤ _ := by
            refine le_trans (mul_le_mul_of_nonneg_left hchild (by positivity)) ?_
            unfold f
            exact le_of_eq (by ring)
      rw [G.exclusion, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, mul_add,
        mul_one, Real.exp_add]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le) ?_
      rw [mul_add]
      refine le_trans (add_le_add (ih _ _ hby hr)
        (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le)) ?_
      rw [mul_sum]
      refine le_trans (add_le_add le_rfl (sum_le_sum per)) ?_
      rw [← mul_sum, ← mul_one_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hd, Real.add_one_le_exp ε]) (by positivity)

/-- A root can have a vector-valued insertion. Its cost also contributes
to the bound at the unrestricted leaf. -/
theorem response_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (start : Finset A) (J : Finset C) (D : C → E)
    {cost : C → ℝ} {ε R : ℝ} (hR : 0 ≤ R) (hit : G.HitBound cost ε)
    (root : (∑ c ∈ J, ‖D c‖ * Real.exp (-cost c) * Real.exp (ε * (G.foot c).card)) ≤ 1)
    (leaf : ∀ c ∈ J, ∀ S Y t,
      G.Reached cost (start \ G.tags c) (G.foot c) S Y t →
      Real.exp (t + cost c) * ‖G.total S ∅‖ ≤ R) :
    ‖∑ c ∈ J, G.total (start \ G.tags c) (G.foot c) • D c‖ ≤ R := by
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (show R * (∑ c ∈ J, ‖D c‖ * Real.exp (-cost c) *
      Real.exp (ε * (G.foot c).card)) ≤ R by simpa using mul_le_mul_of_nonneg_left root hR)
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  have hb : ∀ S Y t, G.Reached cost (start \ G.tags c) (G.foot c) S Y t →
      Real.exp t * ‖G.total S ∅‖ ≤ R * Real.exp (-cost c) := by
    intro S Y t hr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (leaf c hc S Y t hr) (Real.exp_pos _).le)
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel_right]
  have h := G.exclusion_bound _ _ (by positivity) hit hb
  rw [norm_smul]
  exact le_trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (le_of_eq (by ring))

end Estimates

/-- Replace the weights while retaining the same covers. -/
def reweight (w : C → 𝕜) : CoverGas A X C 𝕜 := { G with weight := w }

theorem total_reweight [CommSemiring 𝕜] (S : Finset A) (B : Finset X) (w : C → 𝕜)
    (hag : ∀ c ∈ G.pool, Disjoint (G.foot c) B → w c = G.weight c) :
    (G.reweight w).total S B = G.total S B := by
  refine sum_congr rfl ?_
  intro I h
  obtain ⟨hp, _, hd, _⟩ := G.mem_covers.mp h
  exact prod_congr rfl fun c hc => hag c (hp hc) ((disjoint_biUnion_left ..).mp hd c hc)

/-- After the two copies have been summed inside each component, only
the difference of the root weights is needed. The exterior is unchanged
even if many other components have nonzero weight. -/
theorem change_at [CommRing 𝕜] (S : Finset A) (x : X) (w : C → 𝕜)
    (hag : ∀ c ∈ G.pool, x ∉ G.foot c → w c = G.weight c) :
    (G.reweight w).total S ∅ - G.total S ∅ =
    ∑ c ∈ G.contacts S ∅ x, G.total (S \ G.tags c) (G.foot c) • (w c - G.weight c) := by
  have same := G.total_reweight S (insert x ∅) w (fun c hc hd =>
    hag c hc (disjoint_insert_right.mp hd).1)
  rw [(G.reweight w).exclusion, G.exclusion] at same
  rw [sub_eq_sub_iff_sub_eq_sub.mp same]
  change (∑ c ∈ G.contacts S ∅ x, w c * (G.reweight w).total
    (S \ G.tags c) (∅ ∪ G.foot c)) - _ = _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c hc
  have hx := (G.mem_contacts.mp hc).2.2.2
  rw [empty_union, G.total_reweight _ _ w (fun i hi hd =>
    hag i hi (fun h => disjoint_left.mp hd h hx)), smul_eq_mul]
  ring

theorem Reached.subset {G : CoverGas A X C 𝕜} {cost : C → ℝ} {S S₀ : Finset A}
    {B B₀ : Finset X} {t : ℝ} (h : G.Reached cost S₀ B₀ S B t) : S ⊆ S₀ := by
  induction h with
  | init => exact Subset.rfl
  | step _ _ _ _ ih => exact sdiff_subset.trans ih

/-- Only changed components through the site are charged at the root. -/
def changes (S : Finset A) (x : X) (w : C → 𝕜) : Finset C :=
  (G.contacts S ∅ x).filter (fun c => w c ≠ G.weight c)

/-- The change of an exact cover sum is bounded using only the free
values reached from a changed component. This works over complex scalars. -/
theorem change_bound [NormedField 𝕜] (S : Finset A) (x : X) (w : C → 𝕜)
    {cost : C → ℝ} {ε R : ℝ} (hR : 0 ≤ R)
    (hag : ∀ c ∈ G.pool, x ∉ G.foot c → w c = G.weight c)
    (hit : G.HitBound cost ε)
    (root : (∑ c ∈ G.changes S x w, ‖w c - G.weight c‖ * Real.exp (-cost c) *
      Real.exp (ε * (G.foot c).card)) ≤ 1)
    (leaf : ∀ c ∈ G.changes S x w, ∀ T Y t,
      G.Reached cost (S \ G.tags c) (G.foot c) T Y t →
      Real.exp (t + cost c) * ‖G.total T ∅‖ ≤ R) :
    ‖(G.reweight w).total S ∅ - G.total S ∅‖ ≤ R := by
  rw [G.change_at S x w hag]
  have restrict : (∑ c ∈ G.contacts S ∅ x,
      G.total (S \ G.tags c) (G.foot c) • (w c - G.weight c)) =
      ∑ c ∈ G.changes S x w, G.total (S \ G.tags c) (G.foot c) • (w c - G.weight c) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc h
    have he : w c = G.weight c := by
      by_contra hne
      exact h (mem_filter.mpr ⟨hc, hne⟩)
    rw [he, sub_self, smul_zero]
  rw [restrict]
  exact G.response_bound S (G.changes S x w) (fun c => w c - G.weight c)
    hR hit root leaf

variable (G : CoverGas A X C)

private theorem log_bound {u v R : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |u-v| ≤ min u v * R) : |Real.log u - Real.log v| ≤ R := by
  rw [abs_le] at *
  rw [← Real.log_div hu.ne' hv.ne']
  rcases le_total u v with hle | hle
  · rw [min_eq_left hle] at h
    have ha := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [← neg_neg (Real.log _), ← Real.log_inv, inv_div]
    have hb : v / u ≤ 1 + R := (div_le_iff₀ hu).mpr (by linarith)
    have hc : 0 ≤ Real.log (v / u) := Real.log_nonneg ((one_le_div hu).mpr hle)
    constructor <;> linarith
  · rw [min_eq_right hle] at h
    have ha := Real.log_le_sub_one_of_pos (div_pos hu hv)
    have hb : u / v ≤ 1 + R := (div_le_iff₀ hv).mpr (by linarith)
    have hc : 0 ≤ Real.log (u / v) := Real.log_nonneg ((one_le_div hv).mpr hle)
    constructor <;> linarith

/-- Decay of a logarithmic contrast from a cost per removed label and
a net saving on connected histories starting at a changed component.
The two full partition sums must be positive. Individual weights can
have arbitrary signs. The free sum is needed only after the root
has been removed and the remaining history has been reached. -/
theorem log_influence (S : Finset A) (x : X) (w : C → ℝ)
    {cost : C → ℝ} {ε a d : ℝ}
    (ho : 0 < G.total S ∅) (hn : 0 < (G.reweight w).total S ∅)
    (hag : ∀ c ∈ G.pool, x ∉ G.foot c → w c = G.weight c)
    (hit : G.HitBound cost ε)
    (root : (∑ c ∈ G.changes S x w, |w c - G.weight c| * Real.exp (-cost c) *
      Real.exp (ε * (G.foot c).card)) ≤ 1)
    (free : ∀ c ∈ G.changes S x w, ∀ T Y t,
      G.Reached cost (S \ G.tags c) (G.foot c) T Y t →
      |G.total T ∅| ≤ min ((G.reweight w).total S ∅) (G.total S ∅) *
      Real.exp (a * (S.card - (T.card : ℝ))))
    (gain : ∀ c ∈ G.changes S x w, ∀ T Y t,
      G.Reached cost (S \ G.tags c) (G.foot c) T Y t →
      t + cost c + a * (S.card - (T.card : ℝ)) ≤ -d) :
    |Real.log ((G.reweight w).total S ∅) - Real.log (G.total S ∅)| ≤ Real.exp (-d) := by
  apply log_bound hn ho
  rw [← Real.norm_eq_abs]
  refine G.change_bound S x w (mul_nonneg (le_min hn.le ho.le) (Real.exp_pos _).le) hag hit ?_ ?_
  · simpa only [Real.norm_eq_abs] using root
  · intro c hc T Y t hr
    refine le_trans (mul_le_mul_of_nonneg_left (free c hc T Y t hr)
      (Real.exp_pos _).le) ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gain c hc T Y t hr))
      (le_min hn.le ho.le)

end CoverGas
end Mettapedia.Combinatorics.PolymerGas
