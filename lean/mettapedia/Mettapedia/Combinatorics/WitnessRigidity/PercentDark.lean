import Mettapedia.Combinatorics.WitnessRigidity.PercentOdds

/-!
# Exact single-site recursion for all-zero events
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

omit [Fintype I] in
theorem dark_insert : Dark (insert i S) x ↔ x i = false ∧ Dark S x := by simp [Dark]

omit [Fintype I] in
theorem dark_ignores (hi : i ∉ S) : Ignores (fun x => if Dark S x then 1 else 0) i := by
  intro x y he
  have hh : Dark S x ↔ Dark S y :=
    forall_congr' fun j => forall_congr' fun hj => by
      rw [he j (show j ≠ i from fun h => hi (h ▸ hj))]
  simp only [hh]

theorem dark_open : Dark (S ∪ nb G i) x ↔ Dark S x ∧ Clear G x i := by
  simp [Dark,Clear,or_imp,forall_and]

theorem Law.zero_step (h : Law G ∅ z 179 m) (hi : i ∉ S) :
    bulk m (Dark (insert i S)) =
      bulk m (Dark S) - bulk m (Dark (S ∪ nb G i)) / 180 := by
  let f (x : Bits I) : ℝ := if Dark (S ∪ nb G i) x then 1 else 0
  have hf : Ignores f i := dark_ignores (by simp [hi,h.loop])
  have hg : bulk m (Dark (S ∪ nb G i)) = ∑ x, m x * f x := by
    simp [bulk,keep,f,mul_ite]
  have hu : bulk m (Dark S) - bulk m (Dark (insert i S)) =
      ∑ x, m x * (bit i x * f x) := by
    rw [bulk,bulk,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : m x = 0
    · simp [hx,keep]
    cases he : x i
    · simp [keep,dark_insert,he,bit]
    · have hc : Clear G x i := fun j hj => Bool.eq_false_iff.mpr ((h.support hx).1 hj he)
      by_cases hh : Dark S x <;> simp [keep,dark_insert,he,f,dark_open,hc,bit,hh]
  have hh := h.fixed (notMem_empty i) hf (by
    intro x _ hx
    by_contra hn
    simp [f,dark_open,hn] at hx)
  rw [hg,split_sum m f i,hh]
  linarith only [hu]

theorem dark_mono (h : ∀ x, 0 ≤ m x) (hs : S ⊆ T) :
    bulk m (Dark T) ≤ bulk m (Dark S) :=
  bulk_mono h fun _ _ ht i hi => ht i (hs hi)

theorem Law.extend (h : Law G ∅ z 179 m) (hi : i ∉ S) :
    179 / 180 * bulk m (Dark S) ≤ bulk m (Dark (insert i S)) := by
  rw [h.zero_step hi]
  linarith only [dark_mono h.pos (show S ⊆ S ∪ nb G i from subset_union_left)]

theorem Law.ones (h : Law G ∅ z 179 m) :
    (∑ x, m x * (SkipLaw.ones x : ℝ)) ≤ Fintype.card I / 180 := by
  have hh (i : I) : (∑ x, m x * bit i x) ≤ 1 / 180 := by
    let f : Bits I → ℝ := fun _ => 1
    have hu := h.odds (notMem_empty i) (show Ignores f i from fun _ _ _ => rfl)
      (fun _ => one_pos.le)
    have he := split_sum m f i
    simp only [f,mul_one,h.total] at hu he
    linarith
  simp_rw [ones_bit,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun i _ => hh i)).trans_eq (by simp; ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
