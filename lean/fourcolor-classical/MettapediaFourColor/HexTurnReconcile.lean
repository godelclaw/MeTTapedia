import MettapediaFourColor.HexTurnMixed

/-!
# A disagreement can be transferred to the opposite palette
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

/-- A union of whole connected components. Restriction to one
palette will give a legal change of the second bit. -/
def Quiet (G : SimpleGraph V) (D : V → Prop) (l f : V → F2) :=
  ∀ ⦃x y⦄, ¬ D x → ¬ D y → G.Adj x y → l x = l y → f x = f y

def Clean (G : SimpleGraph V) (D : V → Prop) (l : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x y⦄, ¬ D x → ¬ D y → G.Adj x y → l x = c → l y = c → p x ≠ p y

def Hit (a : I → Fin 3 → V) (p : V → F2) (d : I → Fin 3 → F2) (i : I) (r : Fin 3) :=
  gap (p ∘ a i) r = d i r

def Plan (G : SimpleGraph V) (D : V → Prop) (l : V → F2) (c : F2)
    (a : I → Fin 3 → V) (M : I → Fin 3 → Prop) (d : I → Fin 3 → F2)
    (k : I → Fin 3) :=
  ∃ p, Clean G D l c p ∧ ∀ i, M i (k i) ∧ Hit a p d i (k i)

/-- Toggle comparison r at i while keeping the selected comparisons
at every other opening. -/
def Edit (G : SimpleGraph V) (D : V → Prop) (l : V → F2)
    (a : I → Fin 3 → V) (k : I → Fin 3) (i : I) (r : Fin 3) :=
  ∃ f, Quiet G D l f ∧ gap (f ∘ a i) r = 1 ∧ ∀ j, j ≠ i → gap (f ∘ a j) (k j) = 0

def Exchange (G : SimpleGraph V) (D : V → Prop) (l : V → F2)
    (a b : I → Fin 3 → V) (M : I → Fin 3 → Prop) :=
  ∀ k : I → Fin 3, (∀ i, M i (k i)) → ∀ i r, M i r → r ≠ k i →
    Edit G D l a k i (k i) ∨ Edit G D l b k i r

variable {c : F2}

theorem Edit.adjust (h : Edit G D l a k i r)
    (s : Clean G D l c p) (d : I → Fin 3 → F2) :
    ∃ q, Clean G D l c q ∧ Hit a q d i r ∧
      ∀ j, j ≠ i → Hit a p d j (k j) → Hit a q d j (k j) := by
  by_cases ok : Hit a p d i r
  · exact ⟨p,s,ok,fun _ _ => id⟩
  obtain ⟨f,quiet,hit,keep⟩ := h
  have add (j r) : gap ((p+f) ∘ a j) r = gap (p ∘ a j) r + gap (f ∘ a j) r := by
    simp only [gap,Function.comp_apply,Pi.add_apply]
    abel
  refine ⟨p+f,?_,?_,?_⟩
  · intro x y dx dy xy a b
    simpa only [Pi.add_apply,quiet dx dy xy (a.trans b.symm),ne_eq,add_left_inj]
      using s dx dy xy a b
  · unfold Hit at *
    rw [add,hit,← (f2_add_eq_one_iff_ne _ _).mpr ok,← add_assoc,zmod2_add_self,zero_add]
  intro j ne e
  unfold Hit
  rw [add,keep j ne,add_zero]
  exact e

theorem Edit.change (h : Edit G D l a k i r) (s : Plan G D l c a M d k)
    (m : M i r) [DecidableEq I] :
    Plan G D l c a M d (Function.update k i r) := by
  obtain ⟨p,f,ok⟩ := s
  obtain ⟨q,g,atI,keep⟩ := h.adjust f d
  refine ⟨q,g,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨m,atI⟩
  rw [Function.update_of_ne e]
  exact ⟨(ok j).1,keep _ e (ok j).2⟩

/-- After the right side has come as close as possible, every remaining
disagreement can be resolved on the left without disturbing the other
selected positions. -/
theorem Plan.finish [Finite I] (s : Plan G D l c a M d u) (ok : ∀ i, M i (k i))
    (move : ∀ i, u i ≠ k i → Edit G D l a k i (k i)) :
    Plan G D l c a M d k := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨p,cl,x⟩ := s
  have aux (t : Finset I) : ∃ q, Clean G D l c q ∧
      ∀ j, j ∈ t ∨ u j = k j → Hit a q d j (k j) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨p,cl,fun j h => by rw [← h.resolve_left (notMem_empty _)];exact (x j).2⟩
    | @insert i t _ ih =>
      obtain ⟨q,f,h⟩ := ih
      by_cases eq : u i = k i
      · refine ⟨q,f,?_⟩
        intro j r
        simp only [mem_insert] at r
        apply h
        grind
      obtain ⟨v,g,hit,keep⟩ := (move i eq).adjust f d
      refine ⟨v,g,?_⟩
      intro j r
      by_cases e : j = i
      · subst j
        exact hit
      exact keep _ e (h j (by simpa [e] using r))
  obtain ⟨q,c,h⟩ := aux univ
  exact ⟨q,c,fun j => ⟨ok j,h j (.inl (mem_univ j))⟩⟩

/-- Each side may initially use quite different positions. -/
theorem Exchange.reconcile [Finite I] (h : Exchange G D l a b M)
    (sa : Plan G D l 0 a M d u) (sb : Plan G D l 1 b M e k) :
    ∃ w, Plan G D l 0 a M d w ∧ Plan G D l 1 b M e w := by
  classical
  let _ := Fintype.ofFinite I
  let S := univ.filter (Plan G D l 1 b M e)
  let bad (w : I → Fin 3) := univ.filter fun i => u i ≠ w i
  obtain ⟨w,hw,min⟩ := exists_min_image S (fun w => (bad w).card)
    ⟨k,mem_filter.mpr ⟨mem_univ _,sb⟩⟩
  have right := (mem_filter.mp hw).2
  have valid (i) := (right.choose_spec.2 i).1
  refine ⟨w,sa.finish valid ?_,right⟩
  intro i ne
  have m := (sa.choose_spec.2 i).1
  refine (h w valid i _ m ne).resolve_right ?_
  intro r
  have h' := r.change right m
  have lt : bad (Function.update w i (u i)) ⊂ bad w := by
    refine ⟨?_,fun rev => ?_⟩
    · intro j hj
      by_cases ji : j = i
      · simp [bad,ji] at hj
      simpa [bad,ji] using hj
    have := rev (show i ∈ bad w from mem_filter.mpr ⟨mem_univ _,ne⟩)
    simp [bad] at this
  exact (not_le_of_gt (card_lt_card lt)) (min _ (mem_filter.mpr ⟨mem_univ _,h'⟩))

end
end FourColor.HexTurn
