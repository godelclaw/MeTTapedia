import Mettapedia.Combinatorics.WitnessRigidity.BoundaryDivide

/-!
# The lighter side of any pivot split is extremal
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


structure Tight (f : Finset ι → F) (m r : ℕ) : Prop where
  lower : Vanishes f m
  dim : finrank F (readings f) = 1 + (m+r)
  eq : charge m (weight f) = tariff r

structure First (f : Finset ι → F) (n r : ℕ) extends Tight f (n+1) r where
  big : 4 ≤ r
  minimal : ∀ i b, ¬Tight (cut F i b f) n r

theorem Tight.rank_eq (h : Tight f m r) (p : Pivot f Y) (e : Y.card = m) : rank f Y = r := by
  have t := h.dim
  rw [dimension p,e] at t
  unfold rank
  omega

theorem Tight.light (h : Tight f m r) : weight f < 2*2^m :=
  charge_order.mp (h.eq.trans_lt (tariff_lt _))

theorem Tight.full_other (h : Tight (cut F i b f) Y.card s) (p : Pivot f (insert i Y))
    (hi : i ∉ Y) : rank (cut F i (!b) f) Y = rank f (insert i Y) := by
  have w := lost_le p hi (!b)
  rw [Bool.not_not] at w
  have a := branch_pivot p hi b
  have z := no_high a (by rw [h.eq,h.rank_eq a rfl])
  have := child_rank p hi (!b)
  omega

theorem small_charge (p : Pivot f Y) (large : 3 ≤ rank f Y)
    (lo : a ≤ high f Y) (ha : a ≤ 2) : 3+(a:ℚ) ≤ charge Y.card (weight f) := by
  by_cases sm : high f Y ≤ 3
  · have v := capped p sm
    rw [min_eq_left large] at v
    refine le_trans ?_ v
    norm_cast
    omega
  have h := tariff_mono (show 3 ≤ high f Y by omega)
  rw [tariff_small (by decide)] at h
  have k : (a:ℚ) ≤ 2 := by exact_mod_cast ha
  norm_num at h
  linarith [at_high p]

theorem First.split_pivot (h : First f n r) (p : Pivot f (insert i Y)) (hi : i ∉ Y)
    (e : Y.card = n) :
    ∃ b s, Tight (cut F i b f) n s ∧ (s = 0 ∨ s+1 = r ∨ r = 4 ∧ 1 ≤ s ∧ s ≤ 2) := by
  subst n
  have pr := h.rank_eq p (card_insert_of_notMem hi)
  obtain ⟨b,le⟩ : ∃ b : Bool, rank (cut F i b f) Y ≤ rank (cut F i (!b) f) Y :=
    (le_total _ _ : rank (cut F i false f) Y ≤ rank (cut F i true f) Y ∨
      _).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have x := branch_pivot p hi b
  have y := branch_pivot p hi (!b)
  have w := loss_le p hi (!b)
  rw [Bool.not_not] at w
  have l := loss_le p hi b
  have eq := charge_split f hi b
  rw [card_insert_of_notMem hi,h.eq] at eq
  have a := (child_rank p hi b).trans pr
  have c := (child_rank p hi (!b)).trans pr
  obtain ⟨u,v⟩ := divide h.big le a c (basic x) (basic y)
    (le_trans (mul_le_mul_of_nonneg_left (tariff_mono w) (by norm_num)) (at_high x))
    (le_trans (mul_le_mul_of_nonneg_left (tariff_mono l) (by norm_num)) (at_high y))
    (fun z _ ha => small_charge y z l ha) eq
  have t : Tight (cut F i b f) Y.card (rank (cut F i b f) Y) :=
    ⟨x.lower,dimension x,u⟩
  exact ⟨b,_,t,v.resolve_left fun z => h.minimal i b (z.1 ▸ t)⟩

theorem First.moving (h : First f n r) (i : ι) (both : ∀ b, 0 < weight (cut F i b f)) :
    ∃ Y, i ∉ Y ∧ Y.card = n ∧ Pivot f (insert i Y) := by
  obtain ⟨b,low⟩ : ∃ b, weight (cut F i b f) < 2 * 2^n := by
    have := h.light
    rw [← split i false f,pow_succ] at this
    by_contra! no
    have := no false
    have := no (!false)
    omega
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp (both b))
  have a := p.le (order h.lower i b)
  have z : Y.card = n := by
    by_contra ne
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ Y.card by omega)
    rw [pow_succ] at v
    have := p.minimum
    omega
  have hi : i ∉ Y := by
    intro hy
    have v := p.face_ne (singleton_subset_iff.mpr hy)
    have w := p.detects
    cases b
    · apply v
      exact sum_eq_zero fun x hx => by
        have := mem_inter.mp ((mem_filter.mp hx).2.symm ▸ (mem_singleton_self i) :
          i ∈ x ∩ Y)
        simp [cut_apply,onSide,this.1]
    · apply w
      exact sum_eq_zero fun x hx => by
        have : i ∉ x := fun a => by
          have t := mem_inter.mpr ⟨a,hy⟩
          rw [(mem_filter.mp hx).2] at t
          exact notMem_empty _ t
        simp [cut_apply,onSide,this]
  refine ⟨Y,hi,z,⟨by rw [card_insert_of_notMem hi,z]; exact h.lower,?_⟩⟩
  have w := p.detects
  rw [cut_face f hi,ite_eq_right (notMem_empty i)] at w
  have e := h.lower.constant (by rw [card_insert_of_notMem hi,z])
    (show (if b then insert i ∅ else (∅ : Finset ι)) ⊆ insert i Y by cases b <;> simp)
  intro k
  rw [k] at e
  exact w ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
