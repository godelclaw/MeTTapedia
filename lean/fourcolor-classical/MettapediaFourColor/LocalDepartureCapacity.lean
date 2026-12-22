import MettapediaFourColor.LocalSharedDeparture
import MettapediaFourColor.LocalSharedExterior

/-!
# Exact ranks for a branching change of signs

The common departure has a least matching. Every further choice is
a matching on the vertices free in *all* compulsory systems. It is
copied unchanged to every arrival. Thus a single maximum matching
simultaneously minimizes the rank at the centre and at every branch.
-/

namespace FourColor.Augment.Local.Departure
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V ι : Type} [Fintype V] {G M B : SimpleGraph V} {p : V → F2} {q : ι → V → F2}

def common (G : SimpleGraph V) (p : V → F2) (q : ι → V → F2) : Finset V :=
  Finset.univ.filter fun v => Free (req G p) v ∧ ∀ i, Free (req G (q i)) v

theorem Joint.extra (h : Joint G p q M) :
    Inside G (common G p q) (M \ floorGraph G p q) := by
  refine ⟨⟨sdiff_le.trans h.1.sub,fun _ _ _ a b => h.1.unique a.1 b.1⟩,?_⟩
  rintro x y ⟨m,off⟩
  have spare : ¬(req G p).Adj x y := fun k => off (.inl k)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    avail.mp ((optional h.1).2 ⟨m,spare⟩),?_⟩
  intro i z e
  obtain ⟨_,u⟩ := h.2 i
  have eq : z = y := Classical.byContradiction fun ne => spare
    (u.ready.2 m (.inl ⟨z,e,ne⟩))
  subst z
  exact off (.inr (iSup_adj.mpr ⟨i,.inr ⟨e,fun r => exclude h.1 r m⟩⟩))

private theorem unblocked (b : Inside G (common G p q) B) (i : ι)
    {x y : V} (e : B.Adj x y) : ¬Reject (req G (q i)) x y := by
  rintro (⟨z,k,_⟩|⟨z,k,_⟩)
  · exact (Finset.mem_filter.mp (b.2 e)).2.2 i z k
  exact (Finset.mem_filter.mp (b.2 e.symm)).2.2 i z k

private theorem spare (b : Inside G (common G p q) B) :
    Inside G (Exterior.available (floorGraph G p q)) B := by
  refine ⟨b.1,fun x y e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  obtain ⟨a,c⟩ := (Finset.mem_filter.mp (b.2 e)).2
  rintro z (h|h)
  · exact a z h
  obtain ⟨i,f⟩ := iSup_adj.mp h
  exact f.elim (a z) fun d => c i z d.1

theorem extend (h : Joint G p q (floorGraph G p q)) (b : Inside G (common G p q) B) :
    Joint G p q (floorGraph G p q ⊔ B) := by
  have a {x y : V} (e : B.Adj x y) : Free (floorGraph G p q) x :=
    (Finset.mem_filter.mp ((spare b).2 e)).2
  have s : State G (floorGraph G p q ⊔ B) p := by
    refine ⟨sup_le h.1.sub b.1.sub,?_,fun _ _ g k => h.1.signs g fun e => k (.inl e)⟩
    rintro x y z (e|e) (f|f)
    · exact h.1.unique e f
    · exact (a f _ e).elim
    · exact (a e _ f).elim
    exact b.1.unique e f
  refine ⟨s,fun i => ?_⟩
  obtain ⟨_,u⟩ := h.2 i
  have r : Ready G p (q i) (floorGraph G p q ⊔ B) := by
    refine ⟨u.ready.1.trans le_sup_left,?_⟩
    rintro _ _ (e|e) k
    · exact u.ready.2 e k
    exact (unblocked b i e k).elim
  exact ⟨_,r.realize s (good u.2.1)⟩

theorem joint_iff (h : Joint G p q (floorGraph G p q)) :
    Joint G p q M ↔ ∃ B, Inside G (common G p q) B ∧ M = floorGraph G p q ⊔ B := by
  refine ⟨fun a => ⟨_,a.extra,(sup_sdiff_cancel_right a.lower).symm⟩,?_⟩
  rintro ⟨_,b,rfl⟩
  exact extend h b

def target (G M : SimpleGraph V) (f : V → F2) := pad (req G f) M

omit [Fintype V] in
theorem Joint.targets (h : Joint G p q M) (i : ι) :
    Exact G p (q i) M (target G M (q i)) := by
  obtain ⟨N,k⟩ := h.2 i
  unfold target
  rw [← k.arrival]
  exact k

theorem ranks (h : Joint G p q (floorGraph G p q)) (b : Inside G (common G p q) B) :
    rank (floorGraph G p q ⊔ B) + 2 * size B = rank (floorGraph G p q) ∧
    ∀ i, rank (target G (floorGraph G p q ⊔ B) (q i)) + 2 * size B =
      rank (target G (floorGraph G p q) (q i)) := by
  have d := extend h b
  refine ⟨Exterior.rank_sum h.1 d.1 (spare b),fun i => ?_⟩
  have join : target G (floorGraph G p q ⊔ B) (q i) =
      target G (floorGraph G p q) (q i) ⊔ B := by
    ext x y
    constructor
    · rintro (e|⟨e|e,k⟩)
      · exact .inl (.inl e)
      · exact .inl (.inr ⟨e,k⟩)
      exact .inr e
    rintro ((e|⟨e,k⟩)|e)
    · exact .inl e
    · exact .inr ⟨.inl e,k⟩
    exact .inr ⟨.inr e,unblocked b i e⟩
  have f : Inside G (Exterior.available (target G (floorGraph G p q) (q i))) B := by
    refine ⟨b.1,fun x y e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rintro z (a|a)
    · exact (Finset.mem_filter.mp (b.2 e)).2.2 i z a
    exact (Finset.mem_filter.mp ((spare b).2 e)).2 z a.1
  have nj := (d.targets i).2.1
  rw [join] at nj ⊢
  exact Exterior.rank_sum (h.targets i).2.1 nj f

/-- Pairwise tests supply the least witness. One shared capacity
then decides all rank bounds, including unequal bounds at the leaves. -/
theorem bounded_iff (s : Good G p) (l : ℕ) (r : ι → ℕ) :
    (∃ M, State G M p ∧ rank M ≤ l ∧
      ∀ i, ∃ N, Exact G p (q i) M N ∧ rank N ≤ r i) ↔
    (∀ i j, ∃ M N K, Exact G p (q i) M N ∧ Exact G p (q j) M K) ∧
    rank (floorGraph G p q) ≤ l + 2 * capacity G (common G p q) ∧
    ∀ i, rank (target G (floorGraph G p q) (q i)) ≤ r i + 2 * capacity G (common G p q) := by
  rw [pairwise_iff s]
  constructor
  · rintro ⟨M,a,lm,e⟩
    have d : Joint G p q M := ⟨a,fun i => by obtain ⟨_,k,_⟩ := e i; exact ⟨_,k⟩⟩
    have h := d.restrict le_rfl d.lower
    obtain ⟨B,b,rfl⟩ := (joint_iff h).mp d
    obtain ⟨left,right⟩ := ranks h b
    have up := Nat.mul_le_mul_left 2 (at_most b)
    refine ⟨h,left ▸ Nat.add_le_add lm up,fun i => ?_⟩
    obtain ⟨N,k,u⟩ := e i
    rw [k.arrival] at u
    rw [← right i]
    exact Nat.add_le_add u up
  rintro ⟨h,left,right⟩
  have b := inside G (common G p q)
  have a := extend h b
  obtain ⟨f,g⟩ := ranks h b
  refine ⟨_,a.1,?_,fun i => ⟨_,a.targets i,?_⟩⟩
  · unfold capacity at left
    omega
  specialize right i
  specialize g i
  unfold capacity at right
  omega

end
end FourColor.Augment.Local.Departure
