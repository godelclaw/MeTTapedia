import MettapediaFourColor.LocalSaddle

/-!
# Twelve edits suffice for unrestricted reconfiguration

All legal states communicate. The proof may temporarily discard many
optional edges, and simultaneous edits need not lie in the same ball.
No terminal state is assumed for connectivity. Producing one is a
separate problem.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} (u : Field G)

/-- Some downhill resolution leads into the given component. -/
def Basin (p : V → F2) := ∃ v : Field G, Cool G p v.val ∧ Route (Width 12) u v

theorem enter {p : V → F2} {x : V} (h : Hot G p x) (t : Basin u (turn p x)) :
    Basin u p := by
  obtain ⟨v,a,b⟩ := t
  exact ⟨v,.head ⟨x,h,rfl⟩ a,b⟩

theorem descend {p : V → F2} {x : V} (h : Hot G p x) (t : Basin u p) :
    ∃ y, Hot G p y ∧ Basin u (turn p y) := by
  obtain ⟨v,a,b⟩ := t
  rcases a.cases_head with l|⟨_,⟨y,d,rfl⟩,k⟩
  · exact (stable.mp v.property x (l ▸ h)).elim
  exact ⟨y,d,v,k,b⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem invariant (g : Geometry G) (p : V → F2) (x : V) (hot : Hot G p x) :
    Basin u p ↔ Basin u (turn p x) := by
  generalize eq : (edges G p).card = n
  induction n using Nat.strong_induction_on generalizing p x with
  | h n ih =>
    refine ⟨fun b => ?_,enter u hot⟩
    by_contra outside
    obtain ⟨y,hy,inside⟩ := descend u hot b
    let side := fun i => Basin u (turn p i)
    have link (i j : V) (hi : Hot G p i) (hj : Hot G p j)
        (persist : Hot G (turn p i) j) : side i ↔ side j := by
      have a := ih _ ((drop g hi).trans_eq eq) _ _ persist rfl
      have small := (drop g persist).trans ((drop g hi).trans_eq eq)
      rw [commute p i j] at a small
      rcases alternative g (turn p j) i with h|h
      · exact a.trans (ih _ ((drop g hj).trans_eq eq) _ _ h rfl).symm
      have d := ih _ small _ _ h rfl
      rw [twice] at d
      exact a.trans d
    obtain ⟨P,E,m,c,e⟩ := saddle g side hy inside hot outside
      (fun i j hi hj d persist => d (link i j hi hj persist))
    obtain ⟨v,l,r⟩ := inside
    obtain ⟨w,t⟩ := settle g (turn p x)
    have join : Route (Width 12) v w :=
      bridge g (by omega : 6 * E.card ≤ 12) m e
        (.head ⟨y,hy,rfl⟩ l) (.head ⟨x,hot,rfl⟩ t)
    exact outside ⟨w,t,r.trans join⟩

theorem all_signs (g : Geometry G) (p : V → F2) : Basin u p := by
  let d (r : V → F2) := Finset.univ.filter (fun i => r i ≠ u.val i)
  generalize eq : (d p).card = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases e : p = u.val
    · subst p
      exact ⟨u,.refl,.refl⟩
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    have same : turn p i i = u.val i := by
      have bits : ∀ a b : F2, a ≠ b → a + 1 = b := by decide +kernel
      simp [turn,bits _ _ ne]
    have lt : d (turn p i) ⊂ d p := by
      constructor
      · intro j k
        have h := (Finset.mem_filter.mp k).2
        by_cases f : j = i
        · exact (h (f ▸ same)).elim
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [turn_off p f] at h⟩
      · exact fun sub => (Finset.mem_filter.mp
          (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,ne⟩))).2 same
    have h := ih _ ((Finset.card_lt_card lt).trans_eq eq) _ rfl
    rcases alternative g p i with k|k
    · exact enter u k h
    have a := (invariant u g _ _ k).mp h
    rwa [twice] at a

theorem connected_fields (g : Geometry G) (v : Field G) : Route (Width 12) u v := by
  obtain ⟨w,l,r⟩ := all_signs u g v.val
  rcases l.cases_head with e|⟨_,⟨i,h,_⟩,_⟩
  · exact (show w = v from Subtype.ext e.symm) ▸ r
  exact (stable.mp v.property i h).elim

theorem connected (g : Geometry G) (a b : Actual G) : Walk (Width 12) a b := by
  apply (unrestricted_iff (ok := Width 12) (fun _ _ _ => by simp [Width]) a b).mpr
  exact connected_fields _ g _

/-- Connectivity transfers a terminal witness. It does not construct
the witness from planarity. -/
theorem reaches_terminal (g : Geometry G) (a : Actual G) :
    (∃ b : Actual G, Walk (Width 12) a b ∧ ∀ x, ¬Free b.val.1 x) ↔
    ∃ b : Actual G, ∀ x, ¬Free b.val.1 x := by
  exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,connected g a b,h⟩⟩

end
end FourColor.Augment.Local
