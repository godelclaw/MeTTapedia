import MettapediaFourColor.StraightPoleStarCluster

/-!
# Pairs and triangles in the graph left after deleting the leaves
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open scoped Classical
variable {s : Finset W}

omit [Fintype W] in
theorem stem_neighbours (rule : Closes G)
    (five : ∀ x ∈ s, G.degree x = 5) (low : ∀ x ∈ s, ¬ SeesEight G x)
    (few : ∀ x ∈ s, (atFives G x).card ≤ 2)
    (ps : p ∈ s) (pq : G.Adj p q) (next : Continues G q)
    (xs : x ∈ s) (near : x ∈ atFives G p)
    (yt : G.degree y = 5) (xy : G.Adj x y) : y ∈ atFives G p ∪ atFives G q := by
  have px := (mem_atFives.mp near).1
  have py : p ∈ atFives G q := mem_atFives.mpr ⟨pq.symm,five _ ps⟩
  by_cases same : x = q
  · subst x
    exact Finset.mem_union_right _ (mem_atFives.mpr ⟨xy,yt⟩)
  by_cases back : y = p
  · exact Finset.mem_union_right _ (back ▸ py)
  have ys : y ∈ atFives G x := mem_atFives.mpr ⟨xy,yt⟩
  have pm : p ∈ atFives G x := mem_atFives.mpr ⟨px.symm,five _ ps⟩
  have tall : Continues G x :=
    ⟨five _ xs,Finset.one_lt_card_iff.mpr ⟨y,p,ys,pm,back⟩⟩
  have edge := rule p (five p ps) (low _ ps) _ _ px pq tall next same
  have qm : q ∈ atFives G x := mem_atFives.mpr ⟨edge,next.1⟩
  have two : atFives G x = {p,q} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm))
      (by simpa [pq.ne] using few x xs)).symm
  rw [two,Finset.mem_insert,Finset.mem_singleton] at ys
  rw [ys.resolve_left back]
  exact Finset.mem_union_left _ (mem_atFives.mpr ⟨pq,next.1⟩)

omit [Fintype W] in
theorem stem_set (rule : Closes G) (connected : (G.induce (s : Set W)).Preconnected)
    (five : ∀ x ∈ s, G.degree x = 5) (low : ∀ x ∈ s, ¬ SeesEight G x)
    (few : ∀ x ∈ s, (atFives G x).card ≤ 2)
    (ps : p ∈ s) (qs : q ∈ s) (pq : G.Adj p q)
    (cp : Continues G p) (cq : Continues G q) : s.card ≤ 4 := by
  have st : s ⊆ atFives G p ∪ atFives G q := by
    refine contained_of_closed connected _ ps
      (Finset.mem_union_right _ (mem_atFives.mpr ⟨pq.symm,cp.1⟩)) ?_
    intro x xs near y ys xy
    rcases Finset.mem_union.mp near with m|m
    · exact stem_neighbours rule five low few ps pq cq xs m (five _ ys) xy
    rw [Finset.union_comm]
    exact stem_neighbours rule five low few qs pq.symm cp xs m (five _ ys) xy
  have le := (Finset.card_le_card st).trans (Finset.card_union_le _ _)
  exact le.trans (Nat.add_le_add (few _ ps) (few _ qs))

omit [Fintype W] in
theorem lone_stem (connected : (G.induce (s : Set W)).Preconnected)
    (five : ∀ x ∈ s, G.degree x = 5) (ps : p ∈ s)
    (few : (atFives G p).card ≤ 2)
    (single : ∀ x ∈ s, G.Adj p x → ¬ Continues G x) : s.card ≤ 4 := by
  have st : s ⊆ insert p (atFives G p) := by
    apply contained_of_closed connected _ ps (Finset.mem_insert_self _ _)
    intro x xs m y ys xy
    rcases Finset.mem_insert.mp m with rfl|near
    · exact Finset.mem_insert_of_mem (mem_atFives.mpr ⟨xy,five _ ys⟩)
    have px := (mem_atFives.mp near).1
    have same : y = p := by
      by_contra bad
      exact single _ xs px ⟨five x xs, Finset.one_lt_card_iff.mpr
        ⟨y,p,mem_atFives.mpr ⟨xy,five _ ys⟩,mem_atFives.mpr ⟨px.symm,five _ ps⟩,bad⟩⟩
    exact Finset.mem_insert.mpr (.inl same)
  have le := (Finset.card_le_card st).trans (Finset.card_insert_le _ _)
  omega

theorem FiveChecks.cluster_bound (h : FiveChecks R) (blocked : ¬SmallMove geo)
    (out : ¬DoubleFrom geo (· = 5)) : ClusterBound G := by
  intro s connected five low
  by_cases a : ∃ p ∈ s, 3 ≤ (atFives G p).card
  · obtain ⟨p,ps,m⟩ := a
    exact FiveChecks.star_cluster geo h blocked connected five ps (low _ ps) m
  have few (p) (ps : p ∈ s) : (atFives G p).card ≤ 2 :=
    Nat.le_of_not_gt fun k => a ⟨p,ps,k⟩
  have close := FiveChecks.close_or_move geo h (FiveChecks.branch_leaf geo h blocked) out
  by_cases b : ∃ p ∈ s, Continues G p
  · obtain ⟨p,ps,cp⟩ := b
    by_cases c : ∃ q ∈ s, G.Adj p q ∧ Continues G q
    · obtain ⟨q,qs,pq,cq⟩ := c
      exact stem_set close connected five low few ps qs pq cp cq
    exact lone_stem connected five ps (few _ ps) fun x m e f => c ⟨x,m,e,f⟩
  rcases s.eq_empty_or_nonempty with e|⟨p,ps⟩
  · simp [e]
  exact lone_stem connected five ps (few _ ps) fun x m _ f => b ⟨x,m,f⟩

theorem cluster_bound (h : Guards R) (blocked : ¬SmallMove geo)
    (out : ¬DoubleMove geo) : ClusterBound G :=
  FiveChecks.cluster_bound geo (h.checks geo) blocked (fun z => out (z.low geo))

end
end FourColor.Augment.Local.Straight.Surround
