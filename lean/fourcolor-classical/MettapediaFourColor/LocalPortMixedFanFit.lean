import MettapediaFourColor.LocalPortStrideExact

/-!
# Filling an exchanged prefix followed by an arbitrary suffix
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G E : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}

/-- The order is the left terminal, the common post, the first side
and the remaining colour. The middle vertex can use either side colour. -/
structure Palette where
  l : Ink
  a : Ink
  x : Ink
  y : Ink
  la : l ≠ a
  lx : l ≠ x
  ly : l ≠ y
  ax : a ≠ x
  ay : a ≠ y
  xy : x ≠ y

variable {P : Palette} {c d : Ink} {g : List Pair}

theorem pins (posts : ∀ i ∈ g, i.2 = P.a) (ne : c ≠ d) :
    ∃ us, Fit P.a c P.a g d us :=
  ⟨_,at_posts posts (construct (.inl ne))⟩

/-- A side now matching the terminal breaks the constraint even if both
end pins agree. -/
theorem match_side (posts : ∀ i ∈ g, i.2 = P.a) (hit : ∃ i ∈ g, c = i.1) :
    ∃ us, Fit P.a c P.a g d us := by
  obtain ⟨i,u,v⟩ := hit
  exact ⟨_,at_posts posts (construct (.inr ⟨bar P.a i,List.mem_map_of_mem u,.inr v⟩))⟩

/-- If the left side becomes the terminal colour, the first pair
delivers the fourth colour at the entrance to a free suffix. -/
theorem first_pin (posts : ∀ i ∈ g, i.2 = P.a) (ne : P.y ≠ d) :
    ∃ us, Fit P.a P.l P.y ((P.l,P.a)::g) d us := by
  obtain ⟨us,e⟩ := pins posts ne
  exact ⟨(P.x,P.y)::us,.next ⟨⟨P.lx,⟨P.ax.symm,P.lx.symm⟩,
    P.xy,P.ay.symm,P.ly.symm⟩,P.xy,P.ay.symm⟩ e⟩

/-- Before the first different side, exchange every side and post.
At the first different side the two colours of that pair change the
pin, leaving two unequal pins at the ends of the unmodified suffix. -/
theorem turn (P : Palette) (pre post : List Pair)
    (lead : ∀ i ∈ pre, i = (P.a, P.x)) (tail : ∀ i ∈ post, i.2 = P.a) :
    ∃ us, Fit P.a P.y P.x (pre ++ (P.y,P.a)::post) P.l us := by
  induction pre with
  | nil =>
    obtain ⟨us,e⟩ := pins tail P.lx.symm
    exact ⟨(P.l,P.x)::us,.next ⟨⟨P.ly.symm,⟨P.la,P.ly⟩,
      P.lx,P.ax.symm,P.xy⟩,P.lx,P.ax.symm⟩ e⟩
  | cons i pre ih =>
    obtain rfl := lead _ (.head _)
    obtain ⟨us,e⟩ := ih (fun j u => lead j (.tail _ u))
    exact ⟨(P.l,P.y)::us,.next ⟨⟨P.ly.symm,⟨P.la,P.la⟩,
      P.ly,P.ay.symm,P.ay.symm⟩,P.lx,P.xy.symm⟩ e⟩

theorem after_prefix (P : Palette) (pre post : List Pair)
    (lead : ∀ i ∈ pre, i = (P.a, P.x)) (tail : ∀ i ∈ post, i.2 = P.a) :
    ∃ us, Fit P.a P.l P.y ((P.a,P.x)::(pre ++ (P.y,P.a)::post)) P.l us := by
  obtain ⟨us,e⟩ := turn P pre post lead tail
  exact ⟨(P.x,P.y)::us,.next ⟨⟨P.lx,⟨P.ax.symm,P.ax.symm⟩,
    P.xy,P.ay.symm,P.ay.symm⟩,P.xy,P.xy.symm⟩ e⟩

/-- A bound on the number of actual component exchanges. -/
inductive Done (G : SimpleGraph W) (h : W) (s : List (Tile W)) :
    (W → Ink) → ℕ → Prop
  | finish {p q k} :
      Vertex.Proper (erase G (Hole h s)) p →
      Agrees (Hole h s) p q → Vertex.Proper G q → Done G h s p k
  | exchange {p q k} :
      Vertex.Step (erase G (Hole h s)) p q → Done G h s q k → Done G h s p (k + 1)

theorem Done.realise {k : ℕ} (e : Done G h s p k) :
    ∃ v q, Vertex.Route (erase G (Hole h s)) p v ∧ Vertex.Proper (erase G (Hole h s)) v ∧
      Agrees (Hole h s) v q ∧ Vertex.Proper G q := by
  induction e with
  | finish ok same proper => exact ⟨_,_,.refl,ok,same,proper⟩
  | exchange step _ ih =>
    obtain ⟨v,q,route,ok,same,proper⟩ := ih
    exact ⟨v,q,.head step route,ok,same,proper⟩

theorem restore {k : ℕ} (layout : Layout G h l a s r m)
    (ok : Vertex.Proper (erase G (Hole h s)) p)
    (bl : c ≠ p l) (br : c ≠ p r) (bm : c ≠ p m)
    (row : ∃ us, Fit c (p l) (p a) (s.map (read p)) (p r) us) :
    Done G h s p k := by
  obtain ⟨_,f⟩ := row
  obtain ⟨_,stay,proper,_⟩ := layout.lift ok bl br bm f
  exact .finish ok stay proper

theorem nz {u v : Ink} (ne : u ≠ v) : u + v ≠ 0 :=
  (show ∀ u v : Ink, u ≠ v → u + v ≠ 0 by decide +kernel) _ _ ne

theorem take_root {x y : Ink} (i : W) (e : p i = x) (G : SimpleGraph W) :
    Vertex.flip G p (x+y) i i = y := by
  rw [← e,flip_root]

theorem outside {x y : Ink} {i j : W} (root : p i = x) (a : x ≠ p j) (b : y ≠ p j) :
    Vertex.flip G p (x+y) i j = p j := by
  subst x
  exact flip_off a b

theorem keep_pair {x y : Ink} {i j : W} (v : p j = x ∨ p j = y) :
    Vertex.flip G p (x+y) i j = x ∨ Vertex.flip G p (x+y) i j = y := by
  unfold Vertex.flip
  split
  · exact (show ∀ u x y : Ink, u = x ∨ u = y →
      u+(x+y) = x ∨ u+(x+y) = y by decide +kernel) _ _ _ v
  exact v

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
