import MettapediaFourColor.LocalShift

/-!
# Equal arms at the two ends of the missing edge

The two ends belong to different components of the two-colour graph.
A switch on the first component can make its repeated colour agree
with the second, leaving the second component unchanged.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {x y u v : V}
  {a b : Ink} {f : Sym2 V → Ink}

def exchangeInk (a b : Ink) := if b = 0 ∨ b = a then b else b + a

theorem exchange_add (a b c : Ink) :
    exchangeInk a (b+c) = exchangeInk a b + exchangeInk a c :=
  (show ∀ r s t : Ink, exchangeInk r (s+t) = exchangeInk r s + exchangeInk r t
    by decide +kernel) a b c

def recolour (G : SimpleGraph V) (x : V) (a : Ink) (f : Sym2 V → Ink) (e : Sym2 V) :=
  if ∃ v ∈ e, (tracks G f a).Reachable x v then exchangeInk a (f e) else f e

theorem recolour_eq (e : G.Adj u v) :
    recolour G x a f s(u, v) =
      if (tracks G f a).Reachable x u then exchangeInk a (f s(u,v)) else f s(u,v) := by
  by_cases r : (tracks G f a).Reachable x u
  · have m : ∃ i ∈ s(u,v), (tracks G f a).Reachable x i := ⟨_,Sym2.mem_mk_left _ _,r⟩
    simp only [recolour,ite_eq_left m,ite_eq_left r]
  rw [ite_eq_right r]
  unfold recolour
  split
  next h =>
    obtain ⟨i,z,w⟩ := h
    rcases Sym2.mem_iff.mp z with rfl|rfl
    · exact (r w).elim
    by_contra no
    apply r
    refine w.trans (Adj.reachable (Adj.symm ((on_track e).mpr ?_)))
    exact ⟨fun z => no (by simp [exchangeInk,z]),fun z => no (by simp [exchangeInk,z])⟩
  rfl

theorem Single.recolour (s : Single G x y f) (i : V) (a : Ink) :
    Single G x y (Local.recolour G i a f) := by
  refine ⟨s.edge,?_,?_⟩
  · intro j k e
    rw [recolour_eq e,← s.zero _ _ e]
    split
    · exact (show ∀ a b : Ink, exchangeInk a b = 0 ↔ b = 0 by decide +kernel) _ _
    rfl
  intro j k l m e h d kl km lm
  rw [recolour_eq e,recolour_eq h,recolour_eq d]
  split
  · rw [← exchange_add,← exchange_add,s.sum _ _ _ _ e h d kl km lm]
    simp [exchangeInk]
  exact s.sum _ _ _ _ e h d kl km lm

structure EqualArms (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink)
    (b : Ink) : Prop extends Single G x y f where
  live : b ≠ 0
  left : ∀ i, G.Adj x i → i ≠ y → f s(x,i) = b
  right : ∀ i, G.Adj y i → i ≠ x → f s(y,i) = b

theorem EqualArms.rev (s : EqualArms G x y f b) : EqualArms G y x f b :=
  ⟨s.toSingle.swap,s.live,s.right,s.left⟩

theorem Single.arm (s : Single G x y f) (e : G.Adj x u) (n : u ≠ y) :
    f s(x,u) ≠ 0 := by
  intro z
  exact n (by simpa [s.edge.ne] using (s.zero _ _ e).mp z)

variable [Fintype V] [DecidableRel G.Adj]

theorem Single.same (g : Geometry G) (s : Single G x y f)
    (e : G.Adj x u) (n : u ≠ y) (d : G.Adj x v) (m : v ≠ y) : f s(x,u) = f s(x,v) := by
  obtain ⟨_,k⟩ := s.ends g
  exact ((k _ e).resolve_left (s.arm e n)).trans ((k _ d).resolve_left (s.arm d m)).symm

/-- All flags on the component of y and outside the component of x
retain their original values. -/
theorem Single.balance_of_apart (g : Geometry G) (s : Single G x y f)
    (r : ¬ (tracks G f a).Reachable x y)
    (az : a ≠ 0)
    (absent : ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i, j) ≠ a)
    (e : G.Adj y v) (n : v ≠ x) (t : f s(y, v) = b) :
    ∃ k, EqualArms G x y k b ∧ tracks G k a = tracks G f a ∧
      ∀ i, ¬(tracks G f a).Reachable x i → ∀ j, G.Adj i j → k s(i,j) = f s(i,j) := by
  subst b
  have z := s.swap.arm e n
  have orig (i) (d : G.Adj y i) (m : i ≠ x) := s.swap.same g d m e n
  obtain ⟨u,_,d,_,nu,_,_⟩ := arms g s.edge
  by_cases c : f s(x,u) = f s(y,v)
  · exact ⟨f,⟨s,z,fun _ l h => (s.same g l h d nu.symm).trans c,orig⟩,rfl,
      fun _ _ _ _ => rfl⟩
  refine ⟨_,⟨s.recolour x a,z,?_,?_⟩,?_,?_⟩
  · intro i h m
    rw [recolour_eq h,ite_eq_left (Reachable.refl _),s.same g h m d nu.symm]
    exact (show ∀ a l b : Ink, a ≠ 0 → l ≠ 0 → b ≠ 0 → l ≠ a → b ≠ a →
      l ≠ b → exchangeInk a l = b by decide +kernel) _ _ _ az (s.arm d nu.symm) z
        (absent _ (.inl rfl) _ d) (absent _ (.inr rfl) _ e) c
  · intro i h m
    rw [recolour_eq h,ite_eq_right r,orig _ h m]
  · ext i j
    by_cases h : G.Adj i j
    · rw [on_track h,on_track h,recolour_eq h]
      split
      · exact (show ∀ a b : Ink, (exchangeInk a b ≠ 0 ∧ exchangeInk a b ≠ a) ↔
          b ≠ 0 ∧ b ≠ a by decide +kernel) _ _
      rfl
    simp [tracks,h]
  intro i h j ij
  rw [recolour_eq ij,ite_eq_right h]

theorem Single.balance (g : Geometry G) (nt : ¬TaitColorable G) (s : Single G x y f)
    (az : a ≠ 0)
    (absent : ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i, j) ≠ a)
    (e : G.Adj y v) (n : v ≠ x) (t : f s(y, v) = b) :
    ∃ k, EqualArms G x y k b ∧ tracks G k a = tracks G f a ∧
      ∀ i, ¬(tracks G f a).Reachable x i → ∀ j, G.Adj i j → k s(i,j) = f s(i,j) :=
  s.balance_of_apart g (s.apart g nt az) az absent e n t

theorem Single.equalize (g : Geometry G) (nt : ¬TaitColorable G) (s : Single G x y f) :
    ∃ k b, EqualArms G x y k b := by
  obtain ⟨a,z,h⟩ := s.missing g
  obtain ⟨v,_,d,_,n,_,_⟩ := arms g s.edge.symm
  obtain ⟨k,t,_⟩ := s.balance g nt z h d n.symm rfl
  exact ⟨k,_,t⟩

end
end FourColor.Augment.Local
