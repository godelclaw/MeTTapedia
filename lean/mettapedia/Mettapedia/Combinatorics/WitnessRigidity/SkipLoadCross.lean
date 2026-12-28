import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadActive

/-!
# Live split edges and active split edges consume disjoint parts of the same count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}
variable {C : Type*} {pal : C → Finset (I × I)} {ℓ : ℕ}
variable [Fintype C] {paint : I × I → C}

def acrossCount (G : I → I → Prop) (d : B → Block I) (x : Bits I) (a c : B) :=
  if a = c then 0 else countTo G (pool G d x a) (pool G d x c)

omit [Fintype B] [Fintype C] in
theorem live_cut (h : p ∈ between G (pool G d x a) (pool G d x c)) :
    p ∈ cuts G (arcs G) d a c x ∧ p ∈ cuts G (arcs G) d c a x ∧
      (x p.1 || x p.2) ≠ true := by
  obtain ⟨he,h₁,h₂⟩ := mem_between.mp h
  obtain ⟨hu,hl,hf⟩ := in_pool.mp h₁
  obtain ⟨hv,hr,hg⟩ := in_pool.mp h₂
  have hc : Clean G x p := by
    rintro _ _ (rfl|rfl) h _
    · exact hf _ h
    · exact hg _ h
  exact ⟨mem_filter.mpr ⟨mem_arcs.mpr he,Or.inl ⟨hu,hv⟩,hc⟩,
    mem_filter.mpr ⟨mem_arcs.mpr he,Or.inr ⟨hu,hv⟩,hc⟩,by simp [hl,hr]⟩

omit [Fintype B] [Fintype C] in
theorem split_count (G : I → I → Prop) (d : B → Block I) (x : Bits I) (hn : a ≠ c) :
    countTo G (pool G d x a) (pool G d x c) + countTo G (pool G d x c) (pool G d x a)
        + (lit G (arcs G) d a c x).card ≤ (cuts G (arcs G) d a c x).card := by
  let L := between G (pool G d x a) (pool G d x c)
  let R := between G (pool G d x c) (pool G d x a)
  have he : Disjoint L R :=
    disjoint_left.mpr fun _ hp hq => hn ((pool_apart G d x).unique
      (mem_between.mp hp).2.1 (mem_between.mp hq).2.1)
  have hf : Disjoint (L ∪ R) (lit G (arcs G) d a c x) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hh := (mem_filter.mp hq).2
    rcases mem_union.mp hp with hu|hv
    · exact (live_cut hu).2.2 hh
    · exact (live_cut hv).2.2 hh
  change L.card + R.card + _ ≤ _
  rw [← card_union_of_disjoint he,← card_union_of_disjoint hf]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with hu|hv
  · rcases mem_union.mp hu with hm|hn
    · exact (live_cut hm).1
    · exact (live_cut hn).2.1
  · exact (mem_filter.mp hv).1

theorem Absent.pair (h : Absent G side (palette G paint) d ℓ x)
    (hg : Sparse G k) (hx : Pass d x) (a c : B) :
    2 * acrossCount G d x a c ≤ (lit G (arcs G) d a c x).card +
      (192000 * (twiceIn d x a c).card + Fintype.card C * ℓ) := by
  by_cases hn : a = c
  · simp [acrossCount,hn]
  have ha := h.mask hx hn
  have hb := split_count G d x hn
  rw [reverse hg.sym (pool G d x c) (pool G d x a)] at hb
  have hc := touch_bound hg (twiceIn d x a c)
  rw [acrossCount,ite_eq_right hn]
  omega

theorem Absent.direct (h : Absent G side (palette G paint) d ℓ x)
    (hg : Sparse G k) (hx : Pass d x) :
    2 * (∑ a, ∑ c, acrossCount G d x a c) ≤ 400 * ones x +
      (384000 * (repeated d x).card + Fintype.card C * Fintype.card B ^ 2 * ℓ) := by
  have hh := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => h.pair hg hx a c))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  refine hh.trans (Nat.add_le_add (active_all hg d x) (Nat.add_le_add ?_ ?_))
  · have hu := all_shared d x
    omega
  · exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
