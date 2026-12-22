import MettapediaFourColor.LocalDemandNetwork
import MettapediaFourColor.LocalSharedExterior

/-!
# One residual matching for a connected network

At every field the matching is the propagated demand plus the same
residual matching. The residual uses only vertices free in all fields.
Its size shifts *every* rank by the same amount, so changing it cannot
make a neutral transition strict.
-/

namespace FourColor.Augment.Local.Departure
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V ι : Type} {G B : SimpleGraph V} {T : SimpleGraph ι}
  {q : ι → V → F2} {i j : ι} {x y : V} {M N : ι → SimpleGraph V}

theorem Realizes.determined (h : Realizes G T q M) (k : Realizes G T q N)
    (w : T.Reachable i j) (start : M i = N i) : M j = N j := by
  have eq : M j \ least G T q j = N j \ least G T q j := by
    rw [← h.along w,← k.along w,start]
  exact (sup_sdiff_cancel_right (h.lower j)).symm.trans
    ((congrArg (fun A => least G T q j ⊔ A) eq).trans (sup_sdiff_cancel_right (k.lower j)))

theorem Demand.source (h : Demand G T q i x y) : ∃ k, (req G (q k)).Adj x y := by
  induction h with
  | seed e => exact ⟨_,e⟩
  | carry _ _ _ ih => exact ih

variable [Fintype V]

def reserve (G : SimpleGraph V) (q : ι → V → F2) :=
  Finset.univ.filter fun v => ∀ k, Free (req G (q k)) v

theorem Realizes.residual (h : Realizes G T q M) (root : ∀ j, T.Reachable i j) :
    Inside G (reserve G q) (M i \ least G T q i) := by
  refine ⟨⟨sdiff_le.trans (h.state i).sub,fun _ _ _ a b => (h.state i).unique a.1 b.1⟩,?_⟩
  intro x y e
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j z d => ?_⟩
  rw [h.along (root j)] at e
  have eq := (h.state j).unique (forced (h.state j) d) e.1
  subst z
  exact e.2 (Demand.seed d)

theorem reserve_inside (b : Inside G (reserve G q) B) (T : SimpleGraph ι) (i : ι) :
    Inside G (Exterior.available (least G T q i)) B := by
  refine ⟨b.1,fun x y e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro z d
  obtain ⟨k,c⟩ := Demand.source d
  exact (Finset.mem_filter.mp (b.2 e)).2 k z c

theorem Consistent.add (s : Consistent G T q) (b : Inside G (reserve G q) B) :
    Realizes G T q (fun k => least G T q k ⊔ B) := by
  have a := s.realize
  have f (i : ι) {x y : V} (e : B.Adj x y) : Free (least G T q i) x :=
    (Finset.mem_filter.mp ((reserve_inside b T i).2 e)).2
  have valid (i : ι) : State G (least G T q i ⊔ B) (q i) := by
    refine ⟨sup_le (a.state i).sub b.1.sub,?_,fun _ _ g k =>
      (a.state i).signs g fun e => k (.inl e)⟩
    rintro x y z (e|e) (d|d)
    · exact s e d
    · exact (f i d _ e).elim
    · exact (f i e _ d).elim
    exact b.1.unique e d
  refine ⟨valid,fun i j e => ⟨valid i,valid j,fun x y => ⟨?_,
    necessary (valid i) (valid j) x y⟩⟩⟩
  refine fun step => ((a.link e).2.2 x y).mp ?_
  revert step
  rintro (⟨d|d,k⟩|⟨d|d,k⟩)
  · exact .inl ⟨d,fun u => k (.inl u)⟩
  · exact (k (.inr d)).elim
  · exact .inr ⟨d,fun u => k (.inl u)⟩
  exact (k (.inr d)).elim

theorem Realizes.decompose (h : Realizes G T q M) (root : ∀ j, T.Reachable i j) :
    ∃ B, Inside G (reserve G q) B ∧ ∀ j, M j = least G T q j ⊔ B := by
  refine ⟨_,h.residual root,fun j => ?_⟩
  rw [h.along (root j),sup_sdiff_cancel_right (h.lower j)]

theorem network_ranks (s : Consistent G T q) (b : Inside G (reserve G q) B) (i : ι) :
    rank (least G T q i ⊔ B) + 2 * size B = rank (least G T q i) :=
  Exterior.rank_sum (s.realize.state i) ((s.add b).state i) (reserve_inside b T i)

theorem Realizes.offset (h : Realizes G T q M) (w : T.Reachable i j) :
    rank (M i) + rank (least G T q j) = rank (M j) + rank (least G T q i) := by
  have diff (k : ι) :
      rank (M k) + 2 * size (M k \ least G T q k) = rank (least G T q k) := by
    have d : Inside G (Exterior.available (least G T q k)) (M k \ least G T q k) := by
      refine ⟨⟨sdiff_le.trans (h.state k).sub,fun _ _ _ a b =>
        (h.state k).unique a.1 b.1⟩,?_⟩
      rintro x y ⟨m,off⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z e => ?_⟩
      exact off (((h.state k).unique (h.lower k e) m) ▸ e)
    have calcRank := Exterior.rank_sum (h.consistent.realize.state k)
      (by rw [sup_sdiff_cancel_right (h.lower k)]; exact h.state k) d
    rwa [sup_sdiff_cancel_right (h.lower k)] at calcRank
  have left := diff i
  have right := diff j
  rw [h.along w] at left
  omega

/-- All rank limits are attained together by using one maximum matching
on the common reserve. Every smaller realization has the same forced part. -/
theorem network_bounds_iff (root : ∀ j, T.Reachable i j) (r : ι → ℕ) :
    (∃ M, Realizes G T q M ∧ ∀ k, rank (M k) ≤ r k) ↔
      Consistent G T q ∧ ∀ k, rank (least G T q k) ≤ r k + 2 * capacity G (reserve G q) := by
  constructor
  · rintro ⟨M,h,u⟩
    obtain ⟨B,b,e⟩ := h.decompose root
    refine ⟨h.consistent,fun k => ?_⟩
    rw [← network_ranks h.consistent b k,← e]
    exact Nat.add_le_add (u k) (Nat.mul_le_mul_left 2 (at_most b))
  rintro ⟨s,v⟩
  have b := inside G (reserve G q)
  refine ⟨_,s.add b,fun k => ?_⟩
  have t := network_ranks s b k
  specialize v k
  unfold capacity at v
  omega

end
end FourColor.Augment.Local.Departure
