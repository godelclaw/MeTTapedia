import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalLockedNetwork
import MettapediaFourColor.LocalWalk

/-!
# An exact terminal test for prescribed signs and edit regions

At the chosen index one ordinary maximum matching suffices. There
are no constraints on intermediate ranks. Sharing an index in the
input network requires sharing the complete matching at that index.
-/

namespace FourColor.Augment.Local.Plan
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V ι : Type} {G B : SimpleGraph V} {P : Plan V ι}
  {t : ι} {M : ι → SimpleGraph V}

section
variable [Fintype V]

theorem rank_eq (a : Clear G P) (b : PairingChange (residual G P t) B) :
    rank (base G P t ⊔ B) + 2 * size B = rank (base G P t) := by
  have high := (a.lift b).state t
  rw [home] at high
  have avail : Inside (residual G P t) (Exterior.available (base G P t)) B :=
    ⟨b,fun _ _ e => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((b.sub e).2 t (.refl _)).2.1⟩⟩
  exact Exterior.rank_sum (a.run.state t) high avail

theorem limit_iff (G : SimpleGraph V) (P : Plan V ι) (t : ι) (k : ℕ) :
    (∃ M, Run G P M ∧ rank (M t) ≤ k) ↔
      Clear G P ∧ rank (base G P t) ≤ k + 2 * capacity (residual G P t) Finset.univ := by
  constructor
  · rintro ⟨M,h,bound⟩
    have d := h.remainder t
    have e := rank_eq h.clear d
    rw [sup_sdiff_cancel_right (h.contains t)] at e
    have up := at_most (U := Finset.univ) ⟨d,fun _ _ _ => Finset.mem_univ _⟩
    exact ⟨h.clear,e ▸ Nat.add_le_add bound (Nat.mul_le_mul_left 2 up)⟩
  rintro ⟨a,ok⟩
  have b := (inside (residual G P t) Finset.univ).1
  refine ⟨_,a.lift b,?_⟩
  rw [home]
  have e := rank_eq a b
  unfold capacity at ok
  omega
end

/-- Regions are indexed by *undirected* links of T. In a path, the
two occurrences of a repeated sign field can have different indices. -/
def regions (T : SimpleGraph ι) (q : ι → V → F2) (s : ι)
    (A : SimpleGraph V) (allow : Sym2 ι → Finset (Sym2 V)) : Plan V ι where
  sign := q
  lower i := if i = s then A else ⊥
  upper i := if i = s then A else ⊤
  locks e := {
    Adj := fun i j => T.Adj i j ∧ e ∉ allow s(i, j)
    symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }

theorem regions_iff (T : SimpleGraph ι) (q : ι → V → F2) (s : ι)
    (A : SimpleGraph V) (allow : Sym2 ι → Finset (Sym2 V)) :
    Run G (regions T q s A allow) M ↔
      M s = A ∧ (∀ i, State G (M i) (q i)) ∧
      ∀ ⦃i j⦄, T.Adj i j → ∀ x y, Change (M i) (M j) x y → s(x, y) ∈ allow s(i, j) := by
  constructor
  · intro h
    have u := h.low s
    have v := h.high s
    simp only [regions] at u v
    refine ⟨le_antisymm v u,h.state,?_⟩
    rintro i j a x y d
    by_contra off
    have e : ((regions T q s A allow).locks s(x, y)).Adj i j := ⟨a,off⟩
    exact d.elim (fun f => f.2 (h.fixed e f.1)) (fun f => f.2 (h.fixed e.symm f.1))
  rintro ⟨rfl,h,k⟩
  refine ⟨h,fun i => ?_,fun i => ?_,fun i j x y e m =>
    Classical.byContradiction fun n => e.2 (k e.1 x y (.inl ⟨m,n⟩))⟩
  · by_cases eq : i = s <;> simp [regions,eq]
  by_cases eq : i = s <;> simp [regions,eq]

/-- Every solution reconstructs *all* intermediate states by copying
the extra terminal edges through their respective locked components. -/
theorem finish_iff [Fintype V] (G : SimpleGraph V) (T : SimpleGraph ι)
    (q : ι → V → F2) (s t : ι) (A : SimpleGraph V)
    (allow : Sym2 ι → Finset (Sym2 V)) :
    (∃ M : ι → SimpleGraph V, M s = A ∧ (∀ i, State G (M i) (q i)) ∧
      (∀ ⦃i j⦄, T.Adj i j → ∀ x y, Change (M i) (M j) x y → s(x, y) ∈ allow s(i, j)) ∧
      rank (M t) = 0) ↔
    let P := regions T q s A allow
    Clear G P ∧ rank (base G P t) ≤ 2 * capacity (residual G P t) Finset.univ := by
  have law := limit_iff G (regions T q s A allow) t 0
  simp only [regions_iff,Nat.le_zero,Nat.zero_add,and_assoc] at law
  exact law

/-- Realize a walk in the original state space, with the original
source matching and signs and the permitted regions on its links. -/
theorem finish_walk [Fintype V] {ok : Region V} (start : Actual G)
    {T : SimpleGraph ι} {q : ι → V → F2} {s t : ι}
    {allow : Sym2 ι → Finset (Sym2 V)}
    (path : T.Reachable s t) (first : q s = start.val.2)
    (permitted : ∀ i j, T.Adj i j → ok (allow s(i, j)))
    (test : let R := regions T q s start.val.1 allow
            Clear G R ∧ rank (base G R t) ≤ 2 * capacity (residual G R t) Finset.univ) :
    ∃ b : Actual G, Walk ok start b ∧ ∀ x, ¬Free b.val.1 x := by
  obtain ⟨A,eq,valid,links,zero⟩ :=
    (finish_iff G T q s t start.val.1 allow).mpr test
  let atSite (i : ι) : Actual G := ⟨(A i,q i),valid i⟩
  have source : atSite s = start := Subtype.ext (Prod.ext eq first)
  have go {i j : ι} (w : T.Walk i j) : Walk ok (atSite i) (atSite j) := by
    induction w with
    | nil => exact .refl
    | cons e _ ih => exact .head ⟨_,permitted _ _ e,links e⟩ ih
  refine ⟨atSite t,source ▸ go path.some,fun x f => ?_⟩
  have pos : 0 < rank (A t) := Finset.card_pos.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
  exact pos.ne' zero

theorem colour [Fintype V] [DecidableRel G.Adj]
    (g : Geometry G) (a : Clear G P)
    (b : rank (base G P t) ≤ 2 * capacity (residual G P t) Finset.univ) :
    TaitColorable G := by
  classical
  obtain ⟨M,h,z⟩ := (limit_iff G P t 0).mpr ⟨a,by simpa only [zero_add] using b⟩
  apply terminal g.triples (h.state t)
  intro x f
  exact (not_lt.mpr z) (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩)

end
end FourColor.Augment.Local.Plan
