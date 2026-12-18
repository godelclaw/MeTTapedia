import MettapediaFourColor.LocalAccounting

/-!
# Exact rank of a switch inside a prescribed edge region

Fix the matching outside the region once, for both fields. On each
side insert all compulsory edges, then use a maximum matching of the
remaining free vertices inside the region. The two interior choices
are independent only after the exterior choice has been shared.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace Exterior

variable {V : Type} {G H W M N : SimpleGraph V} {p q : V → F2}

def Admits (G H W : SimpleGraph V) (p : V → F2) : Prop :=
  State G (req G p ⊔ W) p ∧ (req G p ⊔ W) \ H = W

theorem restrict (s : State G M p) (e : M \ H = W) : Admits G H W p := by
  subst W
  have sub : req G p ⊔ (M \ H) ≤ M := sup_le (forced s) sdiff_le
  refine ⟨⟨sub.trans s.sub,fun _ _ _ a b => s.unique (sub a) (sub b),
    fun _ _ g n u => n (.inl ⟨g,u⟩)⟩,?_⟩
  ext i j
  exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨.inr h,h.2⟩⟩

variable [Fintype V]

def available (A : SimpleGraph V) := Finset.univ.filter (Free A)

def cost (G H W : SimpleGraph V) (p : V → F2) :=
  rank (req G p ⊔ W) - 2 * capacity H (available (req G p ⊔ W))

private theorem remainder (s : State G M p) (e : M \ H = W) :
    Inside H (available (req G p ⊔ W)) (M \ (req G p ⊔ W)) := by
  subst W
  have sub : req G p ⊔ (M \ H) ≤ M := sup_le (forced s) sdiff_le
  refine ⟨⟨?_,fun _ _ _ a b => s.unique a.1 b.1⟩,?_⟩
  · intro i j h
    exact Classical.byContradiction fun n => h.2 (.inr ⟨h.1,n⟩)
  intro i j h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z a => h.2 ((s.unique (sub a) h.1) ▸ a)⟩

private theorem rank_sum {A B : SimpleGraph V} (a : State G A p) (b : State G (A ⊔ B) p)
    (h : Inside H (available A) B) : rank (A ⊔ B) + 2 * size B = rank A := by
  have d : Disjoint A.edgeFinset B.edgeFinset := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ u v
    exact (Finset.mem_filter.mp (h.2 (mem_edgeFinset.mp v))).2 j (mem_edgeFinset.mp u)
  have f : size (A ⊔ B) = size A + size B := by
    unfold size
    refine Eq.trans ?_ (Finset.card_union_of_disjoint d)
    congr 1
    ext ⟨i,j⟩
    simp
  have c := count (G := G) (M := A) ⟨a.sub,a.unique⟩
  have t := count (G := G) (M := A ⊔ B) ⟨b.sub,b.unique⟩
  omega

theorem lower (s : State G M p) (e : M \ H = W) : cost G H W p ≤ rank M := by
  have a := (restrict s e).1
  have sub : req G p ⊔ W ≤ M := sup_le (forced s) (e ▸ sdiff_le)
  have eq := sup_sdiff_cancel_right sub
  have h := remainder s e
  have c := rank_sum a (by rw [eq]; exact s) h
  rw [eq] at c
  have := at_most h
  unfold cost
  omega

theorem fill (sub : H ≤ G) (a : Admits G H W p) :
    ∃ M, State G M p ∧ M \ H = W ∧ rank M = cost G H W p := by
  let A := req G p ⊔ W
  let B := optimum H (available A)
  have h : Inside H (available A) B := inside _ _
  have f {i j} (k : B.Adj i j) : Free A i := (Finset.mem_filter.mp (h.2 k)).2
  have b : State G (A ⊔ B) p := by
    refine ⟨sup_le a.1.sub (h.1.sub.trans sub),?_,
      fun _ _ g n => a.1.signs g (fun z => n (.inl z))⟩
    rintro _ _ _ (u|u) (v|v)
    · exact a.1.unique u v
    · exact (f v _ u).elim
    · exact (f u _ v).elim
    exact h.1.unique u v
  refine ⟨_,b,?_,?_⟩
  · refine Eq.trans ?_ a.2
    ext i j
    exact ⟨fun u => ⟨u.1.resolve_right (fun k => u.2 (h.1.sub k)),u.2⟩,
      fun u => ⟨.inl u.1,u.2⟩⟩
  have eq : rank (A ⊔ B) + 2 * size B = rank A := rank_sum a.1 b h
  change rank (A ⊔ B) = rank A - 2 * size B
  omega

/-- The order of the quantifiers matters. One exterior must work for
both tests, even when their independent minima use different edges. -/
theorem joint_iff (sub : H ≤ G) (l r : ℕ) :
    (∃ M N, State G M p ∧ State G N q ∧ M \ H = N \ H ∧ rank M ≤ l ∧ rank N ≤ r) ↔
    ∃ W, Admits G H W p ∧ Admits G H W q ∧ cost G H W p ≤ l ∧ cost G H W q ≤ r := by
  constructor
  · rintro ⟨M,N,s,t,e,ml,nr⟩
    exact ⟨_,restrict s e,restrict t rfl,(lower s e).trans ml,(lower t rfl).trans nr⟩
  rintro ⟨W,a,b,al,br⟩
  obtain ⟨M,s,u,d⟩ := fill sub a
  obtain ⟨N,t,v,f⟩ := fill sub b
  exact ⟨M,N,s,t,u.trans v.symm,d.trans_le al,f.trans_le br⟩

end Exterior
end
end FourColor.Augment.Local
