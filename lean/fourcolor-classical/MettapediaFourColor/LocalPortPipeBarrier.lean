import MettapediaFourColor.LocalPortPipeCount

/-!
# A forced large step, even with no limit on the number of moves

Count original edges, including each dangling arm once and omitting
the deleted edge. The lower bound applies even if a step is allowed
to replace any set of edges and is required only to leave a legal field.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g : Field n} {a : Ink}

theorem Legal.turn_closed (hf : Legal f) (s : Solid f a) : f.turn 0 = f.turn 10 := by
  have t (i : Fin 11) (hi : i ≠ 0) : a = f.turn (i-1) + f.turn i := by
    rcases (show ∀ j : Fin 11, j ≠ 0 → (∃ k, intake k = j) ∨ ∃ k, outlet k = j
        by decide +kernel) i hi with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (hf.links s k).symm.trans (hf.front k).eq
    exact (s 0 k).symm.trans (hf.outer k).eq
  have step (i : Fin 11) (hi : i ≠ 0) (hj : i+1 ≠ 0) :
      f.turn (i-1) = f.turn (i+1) := by
    have e := (t i hi).symm.trans (t (i+1) hj)
    rw [add_sub_cancel_right,add_comm (f.turn i)] at e
    exact add_right_cancel e
  calc
    _ = f.turn 2 := step 1 (by decide) (by decide)
    _ = f.turn 4 := step 3 (by decide) (by decide)
    _ = f.turn 6 := step 5 (by decide) (by decide)
    _ = f.turn 8 := step 7 (by decide) (by decide)
    _ = f.turn 10 := step 9 (by decide) (by decide)

theorem Fork.touch {x y z u v w : Ink} (f : Fork x y z) (g : Fork u v w)
    (e : x ≠ u) : y ≠ v ∨ z ≠ w := by
  by_contra! h
  exact e (by rw [f.eq,g.eq,h.1,h.2])

theorem turn_two (hf : Legal f) (hg : Legal g) (s : Solid f a) (e : Exit g) :
    2 ≤ dist f.turn g.turn := by
  obtain ⟨i,j,ne,u,v⟩ := wires hf hg s (fun t => hg.no_exit t e) 0
  have ch : ∃ k : Fin 11, (k = 0 ∨ k = 10) ∧ f.turn k ≠ g.turn k := by
    by_cases h : f.turn 0 = g.turn 0
    · exact ⟨10,.inr rfl,fun r => e.2 (h.symm.trans ((hf.turn_closed s).trans r))⟩
    exact ⟨0,.inl rfl,h⟩
  obtain ⟨k,hk,h⟩ := ch
  have x : ∃ l, k ≠ l ∧ f.turn l ≠ g.turn l := by
    have b : ∀ i j : Column, i ≠ j → ∀ k : Fin 11, k = 0 ∨ k = 10 →
        (k ≠ outlet i - 1 ∧ k ≠ outlet i) ∨
        (k ≠ outlet j - 1 ∧ k ≠ outlet j) := by decide +kernel
    rcases b i j ne k hk with r|r
    · rcases (hf.outer i).touch (hg.outer i) u with d|d
      · exact ⟨_,r.1,d⟩
      exact ⟨_,r.2,d⟩
    rcases (hf.outer j).touch (hg.outer j) v with d|d
    · exact ⟨_,r.1,d⟩
    exact ⟨_,r.2,d⟩
  obtain ⟨l,kl,t⟩ := x
  exact apart kl h t

def cost (f g : Field n) : ℕ :=
  dist f.pent g.pent + dist f.link g.link + dist f.turn g.turn +
  (∑ j, dist (f.wire j) (g.wire j)) +
  (∑ j, (dist (f.right j) (g.right j) + dist (f.left j) (g.left j))) +
  dist f.top g.top

theorem cross_cost (hf : Legal f) (hg : Legal g) (s : Solid f a) (u : ¬Solid g a) :
    4 * (n + 1) + dist f.pent g.pent + dist f.link g.link + dist f.turn g.turn ≤
      cost f g + 1 := by
  have w (j) : 2 ≤ dist (f.wire j) (g.wire j) := by
    obtain ⟨_,_,p,r,t⟩ := wires hf hg s u j
    exact apart p r t
  have x := Finset.sum_le_sum (s := Finset.univ) fun j _ => w j
  have y := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin n) _ =>
    (w j.castSucc).trans (hf.charge hg j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at x y
  obtain ⟨i,_,_,r,_⟩ := wires hf hg s u (Fin.last n)
  have z : 1 ≤ dist f.top g.top := by
    rcases (hf.cap i).touch (hg.cap i) r with h|h <;> exact point _ h
  unfold cost
  omega

theorem crossing (hf : Legal f) (hg : Legal g) (s : Solid f a) (u : ¬Solid g a) :
    4 * (n + 1) ≤ cost f g := by
  obtain ⟨i,_,_,r,_⟩ := wires hf hg s u 0
  have z : 1 ≤ dist f.turn g.turn := by
    rcases (hf.outer i).touch (hg.outer i) r with h|h <;> exact point _ h
  have t := cross_cost hf hg s u
  omega

theorem direct (hf : Legal f) (hg : Legal g) (s : Solid f a) (e : Exit g) :
    4 * (n + 1) + 3 ≤ cost f g := by
  have x := cross_cost hf hg s (fun t => hg.no_exit t e)
  have y := turn_two hf hg s e
  have w : ∃ i, f.link i ≠ g.link i := by
    by_contra! h
    exact e.1 (hg.closed (fun i => (h i).symm.trans (hf.links s i)))
  obtain ⟨i,u⟩ := w
  have r := point i u
  have v : 1 ≤ dist f.pent g.pent := by
    rcases (hf.inner i).touch (hg.inner i) u with h|h <;> exact point _ h
  omega

theorem barrier {step : Field n → Field n → Prop}
    (valid : ∀ p q, step p q → Legal p → Legal q)
    (small : ∀ p q, step p q → cost p q < 4 * (n + 1))
    (hf : Legal f) (s : Solid f a) (w : Relation.ReflTransGen step f g) : ¬Exit g := by
  suffices t : Legal g ∧ Solid g a from t.1.no_exit t.2
  induction w with
  | refl => exact ⟨hf,s⟩
  | tail _ move ih =>
    have h := valid _ _ move ih.1
    exact ⟨h,Classical.byContradiction fun u => (small _ _ move).not_ge (crossing ih.1 h ih.2 u)⟩

end
end FourColor.Augment.Local.Port.Pipe
