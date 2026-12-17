import MettapediaFourColor.LocalShoreInk

/-!
# Read a rail meeting directly in the cubic graph

The frame advances across two adjacent vertices. Its two new outgoing
edges inherit the rail names in crossed order. All hypotheses are
incidences or equalities between the vertex sets of the two cuts.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f k : Sym2 V → Ink}
  {C D : Frame G I} {w u : Word I} {t : Event I} {x y : V}

structure Rung (C D : Frame G I) (t : Event I) : Prop where
  edge : G.Adj (C.dst (left t)) (C.dst (right t))
  grows : ∀ i, D.side i ↔ C.side i ∨ i = C.dst (left t) ∨ i = C.dst (right t)
  first : D.src (left t) = C.dst (right t)
  last : D.src (right t) = C.dst (left t)
  still : ∀ i, i ≠ left t → i ≠ right t → D.src i = C.src i ∧ D.dst i = C.dst i

def sound (G : SimpleGraph V) (f : Sym2 V → Ink) (x : V) :=
  (∀ i, G.Adj x i → f s(x, i) ≠ 0) ∧
  ∀ i j k, G.Adj x i → G.Adj x j → G.Adj x k → i ≠ j → i ≠ k → j ≠ k →
    f s(x, i) + (f s(x, j) + f s(x,k)) = 0

theorem Proper.preserve {S : V → Prop} (h : Proper G S f) (s : S x)
    (keep : ∀ i, S i → ∀ j, k s(i, j) = f s(i, j)) : sound G k x := by
  constructor
  · intro j a
    rw [keep x s]
    exact h.live _ s _ a
  intro i j l a b c d e m
  rw [keep x s,keep x s,keep x s]
  exact h.sum _ s _ _ _ a b c d e m

theorem Rung.extend (a : Rung C D t) (r : Shows C f w)
    (m : Join t w u) (z : Dye) :
    ∃ k, (∀ i, C.side i → ∀ j, k s(i, j) = f s(i, j)) ∧ Shows D k u ∧
      k s(C.dst (left t),C.dst (right t)) = shade z := by
  let x := C.dst (left t)
  let y := C.dst (right t)
  let A := s(D.src (left t),D.dst (left t))
  let B := s(D.src (right t),D.dst (right t))
  let k := fun b => if b = A then shade (u (left t)) else
    if b = B then shade (u (right t)) else if b = s(x,y) then shade z else f b
  have far (i) : ¬ C.side (D.dst i) := fun v => D.far i ((a.grows _).mpr (.inl v))
  have keep (i) (d : C.side i) (j) : k s(i, j) = f s(i, j) := by
    have xi : i ≠ x := fun v => C.far _ (v ▸ d)
    have yi : i ≠ y := fun v => C.far _ (v ▸ d)
    have n (v : Port I) : i ≠ D.dst v := fun q => far v (q ▸ d)
    simp [k,A,B,a.first,a.last,x,y,show i ≠ C.dst (left t) from xi,
      show i ≠ C.dst (right t) from yi,n]
  have first : D.side x := (a.grows _).mpr (.inr (.inl rfl))
  have last : D.side y := (a.grows _).mpr (.inr (.inr rfl))
  have miss (i : Port I) : s(x,y) ≠ s(D.src i,D.dst i) := by
    intro q
    rcases Sym2.eq_iff.mp q with d|d
    · exact D.far i (d.2 ▸ last)
    exact D.far i (d.1 ▸ first)
  refine ⟨k,keep,?_,?_⟩
  · intro i
    by_cases b : i = left t
    · subst i; exact ite_eq_left rfl
    by_cases c : i = right t
    · subst i
      have l : right t ≠ left t := by simp [right,left]
      simp only [k,A,B,D.inj,ite_true,ite_eq_right l]
    obtain ⟨e,d⟩ := a.still i b c
    rw [e,d,keep _ (C.near i),r,m.remote _ b c]
  exact (ite_eq_right (miss _)).trans ((ite_eq_right (miss _)).trans (ite_eq_left rfl))

variable [Fintype V] [DecidableRel G.Adj]

theorem sound_three (g : Geometry G) {i j l} (e : G.Adj x i) (d : G.Adj x j)
    (b : G.Adj x l) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    {a c z : Dye} (p : f s(x, i) = shade a) (q : f s(x, j) = shade c)
    (r : f s(x, l) = shade z) (m : triple a c z) : sound G f x := by
  have u := list_three g e d b ij il jl
  have eq : shade a + (shade c + shade z) = 0 :=
    (by unfold triple; decide +kernel :
      ∀ a c z, triple a c z → shade a + (shade c + shade z) = 0) _ _ _ m
  constructor
  · intro v h
    rcases u _ h with m|m|m <;> subst v
    · exact p.trans_ne (shade_ne _)
    · exact q.trans_ne (shade_ne _)
    exact r.trans_ne (shade_ne _)
  intro v t y hv ht hy vt vy ty
  rcases u _ hv with m|m|m <;> subst v <;> rcases u _ ht with n|n|n <;> subst t <;>
    rcases u _ hy with o|o|o <;> subst y <;>
    first | contradiction | (simp only [p,q,r]; exact Eq.trans (by ac_rfl) eq)

theorem Rung.advance (a : Rung C D t) (g : Geometry G) (s : Supplies C w)
    (m : Join t w u) : Supplies D u := by
  obtain ⟨f,h,r⟩ := s
  obtain ⟨z,l,v⟩ := (junction ..).mp m.pair
  obtain ⟨k,b,d,p⟩ := a.extend r m z
  have old (i) : k s(C.dst i,C.src i) = shade (w i) := by
    rw [Sym2.eq_swap,b _ (C.near _),r]
  have arm {i j : Port I} {c : Dye} (e : G.Adj (C.dst i) (C.dst j))
      (turn : D.src j = C.dst i) (inside : D.side (C.dst j))
      (col : k s(C.dst i,C.dst j) = shade c)
      (tri : triple (w i) (u j) c) : sound G k (C.dst i) := by
    refine sound_three g (C.edge i).symm (turn ▸ D.edge j) e ?_ ?_ ?_ (old i)
      (show k s(C.dst i,D.dst j) = shade (u j) by rw [← turn,d]) col tri
    · intro a'
      exact D.far j ((a.grows _).mpr (.inl (a' ▸ C.near i)))
    · intro a'
      exact C.far j (a' ▸ C.near i)
    intro a'
    exact D.far j (a'.symm ▸ inside)
  have good (i) (u : D.side i) : sound G k i := by
    rcases (a.grows _).mp u with o|o|o
    · exact h.preserve o b
    · rw [o]
      exact arm a.edge a.last ((a.grows _).mpr (.inr (.inr rfl))) p l
    rw [o]
    exact arm a.edge.symm a.first ((a.grows _).mpr (.inr (.inl rfl))) (by rw [Sym2.eq_swap,p]) v
  exact ⟨k,⟨fun i e => (good i e).1,fun i e => (good i e).2⟩,d⟩

end
end FourColor.Augment.Local.Rails
