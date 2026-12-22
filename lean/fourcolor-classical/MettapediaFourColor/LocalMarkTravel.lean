import MettapediaFourColor.LocalEightPivot
import MettapediaFourColor.LocalGeometric

/-!
# Transport along short cycles

The initial perfect matching stays fixed as a reference. Each step
joins two actual perfect matchings meeting on just one edge. The next
step can change that edge but must keep the entire intervening matching.
Consequently the arc results below can be iterated on intersecting cycles.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {G S F H : SimpleGraph V} {x y a b c d e f : V}
  {R : V → V → V} {p : V → F2} {D : Finset V}

inductive Travel (G S : SimpleGraph V) : SimpleGraph V → Prop
  | start : Travel G S S
  | step {F H : SimpleGraph V} {x y : V} : Travel G S F → Partner G F H x y → Travel G S H

/-- An edge that can carry the mark in the exchange class of S. -/
def Visits (G S : SimpleGraph V) (x y : V) :=
  ∃ F H, Travel G S F ∧ Partner G F H x y

theorem Visits.rev (s : Visits G S x y) : Visits G S y x := by
  obtain ⟨_,_,u,h⟩ := s
  exact ⟨_,_,u,h.rev⟩

theorem Travel.visit (t : Travel G S F) (s : Site G F x y) : Visits G S x y := by
  obtain ⟨_,u⟩ := s
  exact ⟨_,_,t,u⟩

variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem Residual.no_escape (r : Residual G R p D) (u : Partner G F H x y)
    {n : ℕ} : ¬Escape G x y F n := by
  intro t
  induction t generalizing H with
  | here h => exact (r.sites u).1 h
  | step h _ ih => exact ih h.symm

/-- On a pentagon both interior edges of the other arc are attainable.
The two complete matchings cannot use the same one. -/
theorem Visits.five (s : Visits G S x y) (r : Residual G R p D) (g : Geometry G)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (yc : G.Adj y c)
    (ay : a ≠ y) (cx : c ≠ x) (ac : a ≠ c) :
    Visits G S a b ∧ Visits G S b c := by
  obtain ⟨F,H,t,u⟩ := s
  have pick {K L : SimpleGraph V} (v : Partner G K L x y) :=
    v.two_steps g (r.sites v).1 (v.off_arm xa ay).reachable
      (v.rev.off_arm yc cx).reachable ab bc ac
  have h := t.step u
  rcases pick u with w|w <;> rcases pick u.symm with z|z
  · exact ((u.off_other w.choose_spec.mark.1 xa.ne.symm ay).2 z.choose_spec.mark.1).elim
  · exact ⟨t.visit w,h.visit z⟩
  · exact ⟨h.visit z,t.visit w⟩
  exact ((u.off_other w.choose_spec.mark.1.symm cx yc.ne.symm).2 z.choose_spec.mark.1.symm).elim

theorem Visits.six (s : Visits G S x y) (r : Residual G R p D) (g : Geometry G)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (yd : G.Adj y d) (ay : a ≠ y) (dx : d ≠ x)
    (ac : a ≠ c) (bd : b ≠ d) (bx : b ≠ x) :
    ∃ i j u v, middle a b c d i j ∧ middle a b c d u v ∧
      Visits G S i j ∧ Visits G S u v ∧ s(i,j) ≠ s(u,v) := by
  obtain ⟨F,H,t,w⟩ := s
  obtain ⟨i,j,u,v,m,n,l,h,diff⟩ := w.six_pivots g (r.no_escape w) (r.no_escape w.symm)
    xa ab bc cd yd ay dx ac bd bx
  exact ⟨i,j,u,v,m,n,t.visit l,(t.step w).visit h,diff⟩

theorem Visits.seven (s : Visits G S x y) (r : Residual G R p D) (g : Geometry G)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ye : G.Adj y e)
    (ay : a ≠ y) (ex : e ≠ x) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) :
    Visits G S a b ∨ Visits G S b c ∨ Visits G S c d ∨ Visits G S d e := by
  obtain ⟨F,H,t,w⟩ := s
  obtain ⟨K,h,m⟩ : ∃ K, Travel G S K ∧ onArc G K a b c d e := by
    rcases w.seven_pivot g (r.no_escape w) xa ab bc cd de ye ay ex ac bd ce with u|⟨_,v,u⟩
    · exact ⟨_,t,u⟩
    exact ⟨_,t.step v,u⟩
  exact Or.imp h.visit (Or.imp h.visit (Or.imp h.visit h.visit)) m

theorem Visits.eight (s : Visits G S x y) (r : Residual G R p D) (g : Geometry G)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) (yf : G.Adj y f)
    (ay : a ≠ y) (fx : f ≠ x) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f) :
    Visits G S a b ∨ Visits G S b c ∨ Visits G S c d ∨ Visits G S d e ∨ Visits G S e f := by
  obtain ⟨F,H,t,w⟩ := s
  obtain ⟨K,h,m⟩ : ∃ K, Travel G S K ∧ along G K a b c d e f := by
    rcases w.eight_pivot g (r.no_escape w) xa ab bc cd de ef yf ay fx ac bd ce df with
      u|⟨_,v,u|⟨_,q,u⟩⟩
    · exact ⟨_,t,u⟩
    · exact ⟨_,t.step v,u⟩
    exact ⟨_,(t.step v).step q,u⟩
  exact Or.imp h.visit (Or.imp h.visit (Or.imp h.visit (Or.imp h.visit h.visit))) m

end
end FourColor.Augment.Local
