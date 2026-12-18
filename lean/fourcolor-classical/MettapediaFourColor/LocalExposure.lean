import MettapediaFourColor.LocalAccounting
import MettapediaFourColor.AugmentBudget

/-! # Exact simultaneous exposure via the neighbourhood inequalities -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p : V → F2} {X S T : Finset V}

def isolate (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∉ X ∧ j ∉ X
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem isolated (sub : X ⊆ loose G p) :
    State (isolate G X) M p ↔ State G M p ∧ ∀ x ∈ X, Free M x := by
  constructor
  · intro s
    refine ⟨⟨fun _ _ e => (s.sub e).1,s.unique,?_⟩,fun x k _ e => (s.sub e).2.1 k⟩
    intro i j e n h
    exact s.signs ⟨e,fun u => avail.mp (sub u) j ⟨e,h⟩,
      fun u => avail.mp (sub u) i ⟨e.symm,h.symm⟩⟩ n h
  rintro ⟨s,a⟩
  exact ⟨fun i j e => ⟨s.sub e,fun u => a i u j e,fun u => a j u i e.symm⟩,
    s.unique,fun _ _ e => s.signs e.1⟩

theorem loose_isolate (sub : X ⊆ loose G p) :
    loose (isolate G X) p = loose G p := by
  ext i
  rw [avail,avail]
  constructor
  · intro f j h
    exact f j ⟨⟨h.1,fun k => avail.mp (sub k) _ h,
      fun k => avail.mp (sub k) _ h.symm⟩,h.2⟩
  exact fun f j h => f j ⟨h.1.1,h.2⟩

theorem neighbourhood (sub : X ⊆ loose G p) (S : Finset V) :
    neighbours (isolate G X) p S = neighbours G p (S \ X) \ X := by
  ext i
  simp only [neighbours,loose_isolate sub,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨k,j,a,e,h,t⟩
    exact ⟨⟨k,j,⟨a,h⟩,e⟩,t⟩
  rintro ⟨⟨k,j,⟨a,h⟩,e⟩,t⟩
  exact ⟨k,j,a,e,h,t⟩

def Together (G : SimpleGraph V) (p : V → F2) (X : Finset V) :=
  ∃ M, State G M p ∧ rank M = deficit G p ∧ ∀ x ∈ X, Free M x

theorem exposure (h : Good G p) (sub : X ⊆ loose G p) :
    Together G p X ↔
      ∀ S ⊆ loose G p \ X, S.card + X.card ≤ (neighbours G p S \ X).card + deficit G p := by
  have a : Good (isolate G X) p :=
    good ((isolated sub).mpr ⟨base h,fun _ e => avail.mp (sub e)⟩)
  constructor
  · rintro ⟨M,s,c,f⟩ S k
    have d := Augment.necessary ((isolated sub).mpr ⟨s,f⟩)
    have l := d.2 (S ∪ X) (by
      rw [loose_isolate sub]
      exact Finset.union_subset (k.trans Finset.sdiff_subset) sub)
    have dis : Disjoint S X := Finset.disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp (k e)).2
    have eq : (S ∪ X) \ X = S := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun z => z.1.resolve_right z.2,fun e => ⟨.inl e,Finset.disjoint_left.mp dis e⟩⟩
    rwa [neighbourhood sub,eq,c,Finset.card_union_of_disjoint dis] at l
  intro t
  have b : Budget (isolate G X) p (deficit G p) := by
    refine ⟨a,?_⟩
    rw [loose_isolate sub]
    intro S k
    rw [neighbourhood sub]
    have l := t (S \ X) (Finset.sdiff_subset_sdiff k (Finset.Subset.refl _))
    have y := Finset.card_sdiff_add_card_inter S X
    have z := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := X))
    omega
  obtain ⟨M,s,c⟩ := sufficient b
  obtain ⟨d,f⟩ := (isolated sub).mp s
  exact ⟨_,d,le_antisymm c (minimum d),f⟩

theorem hall (h : Good G p) {S : Finset V} (k : S ⊆ loose G p) :
    S.card ≤ (neighbours G p S).card + deficit G p :=
  (Augment.necessary (best_legal h)).2 _ k

theorem nsub (a : S ⊆ T) : neighbours G p S ⊆ neighbours G p T := by
  intro i h
  obtain ⟨k,j,l,e⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨k,j,a l,e⟩

/-- A smallest tight set. All its proper subsets have strict slack. -/
structure Core (G : SimpleGraph V) (p : V → F2) (D : Finset V) : Prop where
  good : Good G p
  inside : D ⊆ loose G p
  tight : D.card = (neighbours G p D).card + deficit G p
  proper : ∀ S, S ⊂ D → S.card < (neighbours G p S).card + deficit G p

theorem core_exists (h : Good G p) : ∃ D, Core G p D := by
  let L := loose G p
  let tight := fun D : Finset V => D ⊆ L ∧ D.card = (neighbours G p D).card + deficit G p
  have e : ∃ D, tight D := by
    by_cases zero : deficit G p = 0
    · exact ⟨∅,Finset.empty_subset _,by simp [neighbours,zero]⟩
    by_contra no
    have b : Budget G p (deficit G p - 1) := by
      refine ⟨h,fun S k => ?_⟩
      have l := hall h k
      have n : S.card ≠ (neighbours G p S).card + deficit G p := fun d => no ⟨S,k,d⟩
      omega
    obtain ⟨M,s,c⟩ := sufficient b
    have := minimum s
    omega
  let A := Finset.univ.filter tight
  obtain ⟨D,k,t⟩ := A.exists_min_image Finset.card (by
    obtain ⟨D,z⟩ := e
    exact ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩⟩)
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp k).2
  refine ⟨D,h,a,b,?_⟩
  intro S s
  have u := s.1.trans a
  exact lt_of_le_of_ne (hall h u) fun eq =>
    (Finset.card_lt_card s).not_ge (t S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,eq⟩))

end
end FourColor.Augment.Local
