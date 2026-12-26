import Mettapedia.Combinatorics.WitnessRigidity.Priced

/-!
# When every representative survives a change of observations

At a fixed finite universe of witnesses, every old reduction works after
a change of observations exactly when each new threshold test is a union
of old tests. There is no requirement that one old continuation serve
every row of a new test. When the criterion fails, deleting just one row
from a suitable menu already breaks preservation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
variable {W X Y Z P Q U : Type*} [Preorder P] [Preorder Q] [Preorder U]

def Safe (R : W → X → Prop) (p : W → X → P)
    (S : W → Y → Prop) (q : W → Y → Q) (t : Finset W) :=
  ∀ s ⊆ t, ∀ d ⊆ s, Covers R p s d → Covers S q s d

/-- An old observation may depend on both the new continuation and the
row being replaced. The implication must hold for every possible substitute. -/
def Refines (R : W → X → Prop) (p : W → X → P)
    (S : W → Y → Prop) (q : W → Y → Q) (t : Finset W) :=
  ∀ w ∈ t, ∀ y, S w y → ∃ x, R w x ∧
    ∀ v ∈ t, R v x → p v x ≤ p w x → S v y ∧ q v y ≤ q w y

variable {R : W → X → Prop} {S : W → Y → Prop} {T : W → Z → Prop}
    {p : W → X → P} {q : W → Y → Q} {u : W → Z → U} {s d t : Finset W}

theorem Refines.safe (h : Refines R p S q t) : Safe R p S q t := by
  intro s hs d hd hc w hw y hy
  obtain ⟨x, hx, lift⟩ := h w (hs hw) y hy
  obtain ⟨v, hv, e, le⟩ := hc w hw x hx
  exact ⟨v, hv, lift v (hs (hd hv)) e le⟩

/-- It suffices to check single deletions, but on all submenus. -/
theorem deletion_witness [DecidableEq W] (h : ¬ Refines R p S q t) :
    ∃ w ∈ t, ∃ d ⊆ t, w ∉ d ∧ Covers R p (insert w d) d ∧
      ¬ Covers S q (insert w d) d := by
  classical
  unfold Refines at h
  push Not at h
  obtain ⟨w, hw, y, hy, bad⟩ := h
  let d := t.filter (fun v => ¬ (S v y ∧ q v y ≤ q w y))
  refine ⟨w, hw, d, filter_subset _ _, ?_, ?_, ?_⟩
  · exact fun e => (mem_filter.mp e).2 ⟨hy, le_rfl⟩
  · intro a ha x hx
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨v, hv, e, le, fail⟩ := bad x hx
      exact ⟨v, mem_filter.mpr ⟨hv, fun b => fail b.1 b.2⟩, e, le⟩
    · exact ⟨a, ha, hx, le_rfl⟩
  · intro hc
    obtain ⟨v, hv, e⟩ := hc w (mem_insert_self _ _) y hy
    exact (mem_filter.mp hv).2 e

theorem safe_iff : Safe R p S q t ↔ Refines R p S q t := by
  classical
  refine ⟨fun h => ?_, Refines.safe⟩
  by_contra bad
  obtain ⟨w, hw, d, hd, _, hc, fail⟩ := deletion_witness bad
  exact fail (h _ (insert_subset hw hd) d (subset_insert _ _) hc)

theorem safe_iff_deletions [DecidableEq W] : Safe R p S q t ↔
    ∀ w ∈ t, ∀ d ⊆ t, w ∉ d → Covers R p (insert w d) d → Covers S q (insert w d) d := by
  refine ⟨fun h w hw d hd _ => h _ (insert_subset hw hd) d (subset_insert _ _), fun h => ?_⟩
  rw [safe_iff]
  by_contra bad
  obtain ⟨w, hw, d, hd, ne, hc, fail⟩ := deletion_witness bad
  exact fail (h w hw d hd ne hc)

theorem Safe.trans (h : Safe R p S q t) (k : Safe S q T u t) : Safe R p T u t :=
  fun s hs d hd hc => k s hs d hd (h s hs d hd hc)

theorem Safe.restrict (h : Safe R p S q t) (sub : s ⊆ t) : Safe R p S q s :=
  fun a ha => h a (ha.trans sub)

theorem Safe.private_of (h : Safe R p S q t) (hs : s ⊆ t) (m : Private S q s) :
    Private R p s :=
  private_iff.mpr fun d hd hc => m.forced hd (h s hs d hd hc)

theorem Safe.width_le (h : Safe R p S q t) : width S q t ≤ width R p t :=
  width_le_iff.mpr fun _ hs m => width_le_iff.mp le_rfl _ hs (h.private_of hs m)

/-- The set of witnesses recognized by a union of old budget tests. -/
def UnionOfTests (R : W → X → Prop) (p : W → X → P) (t a : Finset W) :=
  ∃ J : Set (X × P), (a : Set W) = ⋃ z ∈ J, (tests R p t z : Set W)

theorem union_iff {a : Finset W} :
    UnionOfTests R p t a ↔ ∀ w ∈ a, ∃ z, w ∈ tests R p t z ∧ tests R p t z ⊆ a := by
  constructor
  · rintro ⟨J, e⟩ w hw
    have mem : w ∈ (a : Set W) := hw
    rw [e] at mem
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp mem
    obtain ⟨hj, hx⟩ := Set.mem_iUnion.mp hz
    refine ⟨z, hx, fun v hv => ?_⟩
    change v ∈ (a : Set W)
    rw [e]
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hj, hv⟩⟩
  · intro h
    refine ⟨{z | tests R p t z ⊆ a}, Set.ext fun w => ?_⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred, mem_coe]
    constructor
    · intro hw
      obtain ⟨z, hx, sub⟩ := h w hw
      exact ⟨z, sub, hx⟩
    · rintro ⟨_, sub, hx⟩
      exact sub hx

theorem safe_iff_unions :
    Safe R p S q t ↔ ∀ z, UnionOfTests R p t (tests S q t z) := by
  rw [safe_iff]
  constructor
  · rintro h ⟨y,b⟩
    apply union_iff.mpr
    intro w hw
    obtain ⟨ht, hy, hb⟩ := mem_tests.mp hw
    obtain ⟨x, hx, lift⟩ := h w ht y hy
    refine ⟨(x, p w x), mem_tests.mpr ⟨ht, hx, le_rfl⟩, fun v hv => ?_⟩
    obtain ⟨hv, e, le⟩ := mem_tests.mp hv
    obtain ⟨ok, cost⟩ := lift v hv e le
    exact mem_tests.mpr ⟨hv, ok, cost.trans hb⟩
  · intro h w hw y hy
    obtain ⟨⟨x,b⟩, hx, sub⟩ := union_iff.mp (h (y, q w y)) w
      (mem_tests.mpr ⟨hw, hy, le_rfl⟩)
    obtain ⟨_, hx, hb⟩ := mem_tests.mp hx
    exact ⟨x, hx, fun v hv e le =>
      (mem_tests.mp (sub (mem_tests.mpr ⟨hv, e, le.trans hb⟩))).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.Priced
