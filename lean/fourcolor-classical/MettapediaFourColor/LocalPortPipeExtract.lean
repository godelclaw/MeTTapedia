import MettapediaFourColor.LocalPortPipeWrite

/-!
# Extracting a genuine component from a two-colour change

This argument works in any cubic graph. At a surviving vertex, changing
one edge forces the change of the other active edge. Starting at a
specified changed arm therefore gives a legal subchange, including
all its dangling ends.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
  {p q : Sym2 V → Ink} {x y i j k l r : V} {a : Ink}

def Substitution (G : SimpleGraph V) (a : Ink) (p q : Sym2 V → Ink) :=
  ∀ i j, G.Adj i j → q s(i, j) = p s(i, j) ∨ q s(i, j) = exchangeInk a (p s(i, j))

omit [∀ v, Fintype (G.neighborSet v)] in
theorem Substitution.active (t : Substitution G a p q) (e : G.Adj i j)
    (d : p s(i, j) ≠ q s(i, j)) : p s(i, j) ≠ a := by
  intro b
  have v := (t i j e).resolve_left d.symm
  exact d (v.trans (by simp [b,exchangeInk])).symm

theorem Substitution.next (t : Substitution G a p q) (ha : a ≠ 0)
    (c : ∀ v, G.degree v = 3) (o : Opened G x y p) (u : Opened G x y q)
    (h : Interior x y i) (e : G.Adj i j) (d : p s(i, j) ≠ q s(i, j))
    (f : G.Adj i k) (v : p s(i, k) ≠ a) : p s(i, k) ≠ q s(i, k) := by
  by_cases b : j = k
  · exact b ▸ d
  classical
  let z := ((G.neighborFinset i).erase j).erase k
  have n : z.card = 1 := by
    unfold z
    rw [Finset.card_erase_of_mem (by simp [f,Ne.symm b]),Finset.card_erase_of_mem
      (by simp [e]),card_neighborFinset_eq_degree,c]
  obtain ⟨l,r⟩ := Finset.card_eq_one.mp n
  have m : l ∈ z := by rw [r]; simp
  simp only [z,Finset.mem_erase,mem_neighborFinset] at m
  have w : Fork (p s(i, l)) (p s(i, j)) (p s(i, k)) :=
    ⟨o.live h m.2.2,o.live h e,o.live h f,o.sum i h l j k m.2.2 e f m.2.1 m.1 b⟩
  have z' := w.missing ha (t.active e d) v
  have a' : p s(i, l) = q s(i, l) :=
    Classical.byContradiction fun h => t.active m.2.2 h z'
  intro eq
  have ep := (ink_zero _ _).mp (o.sum i h j k l e f m.2.2 b m.2.1.symm m.1.symm)
  have eq' := (ink_zero _ _).mp (u.sum i h j k l e f m.2.2 b m.2.1.symm m.1.symm)
  exact d (by rw [ep,eq',eq,a'])

theorem Substitution.along (t : Substitution G a p q) (ha : a ≠ 0)
    (c : ∀ v, G.degree v = 3) (o : Opened G x y p) (u : Opened G x y q)
    (e : G.Adj r j) (d : p s(r, j) ≠ q s(r, j))
    (w : (strand G x y p a).Reachable r i) : ∃ k, G.Adj i k ∧ p s(i, k) ≠ q s(i, k) := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact ⟨_,e,d⟩
  | @tail v l _ a' ih =>
    obtain ⟨k,b,x'⟩ := ih
    refine ⟨v,a'.2.2.1.symm,?_⟩
    rw [Sym2.eq_swap]
    exact t.next ha c o u a'.1 b x' a'.2.2.1 a'.2.2.2

theorem Substitution.part (t : Substitution G a p q) (ha : a ≠ 0)
    (c : ∀ v, G.degree v = 3) (o : Opened G x y p) (u : Opened G x y q)
    (hr : Interior x y r) (e : G.Adj r j) (d : p s(r, j) ≠ q s(r, j)) (f : G.Adj i k) :
    turn G x y p a r s(i, k) = p s(i, k) ∨ turn G x y p a r s(i, k) = q s(i, k) := by
  have m (i k) (h : Interior x y i) (g : G.Adj i k) :
      turn G x y p a r s(i, k) = p s(i, k) ∨ turn G x y p a r s(i, k) = q s(i, k) := by
    rw [(turn_change o ha hr).read i h k g]
    split
    next w =>
      obtain ⟨b,hb,db⟩ := t.along ha c o u e d w
      by_cases v : p s(i, k) = a
      · exact .inl (by simp [v,exchangeInk])
      exact .inr ((t i k g).resolve_left (t.next ha c o u h hb db g v).symm).symm
    exact .inl rfl
  by_cases v : s(i, k) = s(x, y)
  · left
    rw [v,(turn_change o ha hr).gap,(o.zero _ _ o.edge).mpr rfl]
  rcases one_end f v with b|b
  · exact m _ _ b f
  rw [Sym2.eq_swap]
  exact m _ _ b f.symm

end
end FourColor.Augment.Local.Port.Pipe
