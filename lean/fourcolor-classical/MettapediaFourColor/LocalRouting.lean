import MettapediaFourColor.LocalPad

/-!
# Routing a set of defects on a prescribed graph

Every closed set must see even demand. Conversely pick a defect,
find a second one in its component and join them by a walk. Addition
is modulo two, so different walks can share any number of edges.
The proof gives one symmetric edge assignment with the exact demand.
-/

namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {A : SimpleGraph V} {x y : V}

def stays (A : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ ⦃i j⦄, S i → A.Adj i j → S j

theorem stays.walk {S : V → Prop} (c : stays A S) {i j} (u : S i) (e : A.Reachable i j) :
    S j := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => exact u
  | tail _ a ih => exact c ih a

def dot (i j : V) : F2 := if j = i then 1 else 0

def line (x y i j : V) : F2 := if i = x then dot y j else 0

theorem twice (a : F2) : a+a = 0 := (show ∀ z : F2, z+z = 0 by decide) a

variable [Fintype V] {r t : V → F2}

def evenOn (A : SimpleGraph V) (r : V → F2) : Prop :=
  ∀ S, stays A S → ∑ i, (if S i then r i else 0) = 0

structure Runs (A : SimpleGraph V) (w : V → V → F2) (r : V → F2) : Prop where
  sym : ∀ i j, w i j = w j i
  off : ∀ ⦃i j⦄, ¬A.Adj i j → w i j = 0
  sum : ∀ i, ∑ j, w i j = r i

variable {w v : V → V → F2}

theorem Runs.add (a : Runs A w r) (b : Runs A v t) : Runs A (w+v) (r+t) := by
  refine ⟨fun i j => congrArg₂ (·+·) (a.sym i j) (b.sym i j),
    fun _ _ e => by simp [a.off e,b.off e],fun i => ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, a.sum, b.sum]

theorem Runs.even (a : Runs A w r) : evenOn A r := by
  intro S c
  let f := fun u : V × V => if S u.1 then w u.1 u.2 else 0
  have z : ∑ u, f u = 0 := by
    apply Finset.sum_involution (fun x _ => Prod.swap x)
    · rintro ⟨i,j⟩ _
      change f (i,j) + f (j,i) = 0
      by_cases h : A.Adj i j
      · have d : S i ↔ S j := ⟨fun u => c u h,fun u => c u h.symm⟩
        simp only [f,d,a.sym i j,twice]
      simp [f,a.sym j i,a.off h]
    · rintro ⟨i,j⟩ _ u e
      have b : j = i := congrArg Prod.fst e
      subst j
      exact u (by simp [f,a.off])
    · exact fun _ _ => Finset.mem_univ _
    exact fun _ _ => rfl
  rw [Fintype.sum_prod_type] at z
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
  by_cases h : S i <;> simp [h,f,a.sum]

theorem line_sum (x y i : V) : ∑ j, line x y i j = dot x i := by
  by_cases h : i = x <;> simp [h,line,dot]

theorem step (e : A.Adj x y) :
    Runs A (line x y + line y x) (dot x + dot y) := by
  refine ⟨fun i j => ?_,fun i j a => ?_,fun i => ?_⟩
  · have u (a b : V) : line a b i j = line b a j i := by
      by_cases h : i = a <;> by_cases k : j = b <;> simp [line,dot,h,k]
    simp only [Pi.add_apply,u x y,u y x,add_comm]
  · have l : i = x → j ≠ y := by rintro rfl rfl; exact a e
    have d : i = y → j ≠ x := by rintro rfl rfl; exact a e.symm
    simp only [Pi.add_apply,line,dot]
    split <;> split <;> simp_all
  simp only [Pi.add_apply, Finset.sum_add_distrib,line_sum]

theorem path (p : A.Reachable x y) : ∃ w, Runs A w (dot x + dot y) := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl =>
    exact ⟨0,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp⟩
  | @tail i j _ h ih =>
    obtain ⟨w,b⟩ := ih
    have a : dot i + dot i = 0 := funext fun _ => twice _
    exact ⟨_,by simpa only [← add_assoc,add_assoc (dot x) (dot i) (dot i),a,
      add_zero] using b.add (step h)⟩

theorem evenOn.add (a : evenOn A r) (b : evenOn A t) : evenOn A (r+t) := by
  intro S c
  simp only [Pi.add_apply,ite_add_zero, Finset.sum_add_distrib,a S c,b S c,add_zero]

theorem evenOn.other (a : evenOn A r) (h : r x ≠ 0) :
    ∃ y, A.Reachable x y ∧ y ≠ x ∧ r y ≠ 0 := by
  let S := A.Reachable x
  have b := a S (fun _ _ d e => d.trans e.reachable)
  by_contra! p
  apply h
  have d : ∑ i, (@ite F2 (S i) (Classical.propDecidable _) (r i) 0) = r x := by
    rw [Finset.sum_eq_single x]
    · simp [show S x from .refl x]
    · intro i _ ne
      split
      · exact p i (by assumption) ne
      rfl
    simp
  exact d.symm.trans b

/-- Eliminate two nonzero endpoints at a time. No disjoint-path hypothesis. -/
theorem fill {r : V → F2} (a : evenOn A r) : ∃ w, Runs A w r := by
  classical
  by_cases b : ∃ x, r x ≠ 0
  · obtain ⟨x,h⟩ := b
    obtain ⟨y,d,ne,k⟩ := a.other h
    obtain ⟨v,u⟩ := path d
    obtain ⟨w,z⟩ := fill (a.add u.even)
    have t : (dot x + dot y) + (dot x + dot y) = 0 := funext fun _ => twice _
    exact ⟨_,by simpa only [add_assoc r,t,add_zero] using z.add u⟩
  push Not at b
  exact ⟨0,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp [b]⟩
termination_by (Finset.univ.filter fun i => r i ≠ 0).card
decreasing_by
  have one : ∀ a : F2, a ≠ 0 → a = 1 := by decide
  apply Finset.card_lt_card
  constructor
  · intro i e
    by_cases q : i = x
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.symm ▸ h⟩
    by_cases j : i = y
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.symm ▸ k⟩
    simpa [dot,q,j] using e
  intro e
  have bad := e (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩)
  simp [dot,ne.symm,one _ h] at bad

theorem iff_even : (∃ w, Runs A w r) ↔ evenOn A r :=
  ⟨fun ⟨_,b⟩ => b.even,fill⟩

end
end FourColor.Augment.Local.Route
