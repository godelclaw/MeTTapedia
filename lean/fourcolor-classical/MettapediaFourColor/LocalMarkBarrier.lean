import MettapediaFourColor.LocalMarkTravel

/-!
# Detecting closed sets at a fixed mark

Restrict the early exchanges to one marked edge. A proposed next mark
must join the two odd complementary cycles. It suffices to separate the
two cycles by labels constant off the current matching and show that no
permitted edge joins those two labels. The labels need not classify all
components. The argument allows arbitrarily many changes of partner.
-/

namespace FourColor.Augment.Local
open SimpleGraph

variable {V : Type} {G F H K : SimpleGraph V} {x y i j : V}

/-- Each step keeps the entire new matching, including any remote changes. -/
def Pinned (G : SimpleGraph V) (x y : V) :=
  Relation.ReflTransGen (fun A B => Partner G A B x y)

theorem Pinned.travel (h : Pinned G x y F H) : Travel G F H := by
  induction h with
  | refl => exact .start
  | tail _ p ih => exact ih.step p

theorem Pinned.closed {C : SimpleGraph V → Prop}
    (keep : ∀ {A B}, C A → Partner G A B x y → C B)
    (start : C F) (h : Pinned G x y F H) : C H := by
  induction h with
  | refl => exact start
  | tail _ p ih => exact keep ih p

variable {W : Type} {c : V → W}

theorem agrees_off (flat : ∀ i j, (G \ F).Adj i j → c i = c j)
    (s : (G \ F).Reachable x y) : c x = c y := by
  obtain ⟨w⟩ := s
  induction w with
  | nil => rfl
  | cons h _ ih => exact (flat _ _ h).trans ih

/-- Two distinct labels prevent immediate completion. An edge that does
not join them in either direction cannot be the next pivot. -/
theorem excludes_site [Finite V] (p : Partner G F H x y)
    (flat : ∀ i j, (G \ F).Adj i j → c i = c j) (apart : c x ≠ c y)
    (miss : ¬ (c x = c i ∧ c y = c j ∨ c x = c j ∧ c y = c i)) : ¬Site G F i j := by
  rintro ⟨K,q⟩
  apply miss
  rcases (p.link (fun h => apart (agrees_off flat h)) q).2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨agrees_off flat l,agrees_off flat r⟩
  exact .inr ⟨agrees_off flat l,agrees_off flat r⟩

namespace Partner

/-- Propagate a single choice. At a vertex other than the two ends of
the mark and a chosen seed, an earlier neighbour's decision determines
whether the edge back to it is taken. In a cubic graph this decides the
mate, since the current matching already forbids the third edge. -/
theorem force (p : Partner G F K x y) (m : Full G H)
    (z : V) (r : V → ℕ) (prev : V → V) (mate : V → V)
    (chosen : ∀ i, H.Adj i (mate i)) (atMark : H.Adj x y)
    (seed : K.Adj z (mate z))
    (chain : ∀ i, i = x ∨ i = y ∨ i = z ∨
      (r (prev i) < r i ∧ ∀ j, G.Adj i j → ¬F.Adj i j →
        (j = prev i ↔ mate (prev i) = i) → j = mate i)) :
    K = H := by
  have fixMate (i : V) : K.Adj i (mate i) := by
    induction i using WellFounded.induction (measure r).wf with
    | _ i ih =>
      by_cases a : i = x
      · subst i
        rw [m.unique (chosen _) atMark]
        exact p.mark.2
      by_cases b : i = y
      · subst i
        rw [m.unique (chosen _) atMark.symm]
        exact p.mark.2.symm
      rcases ((chain i).resolve_left a).resolve_left b with rfl | ⟨drop,step⟩
      · exact seed
      have old := ih _ drop
      obtain ⟨j,e⟩ := p.second.hit i
      have off : ¬F.Adj i j := by
        intro f
        rcases Sym2.eq_iff.mp ((p.shared i j).mp ⟨f,e⟩) with l | l
        · exact a l.1
        exact b l.1
      have same : j = prev i ↔ mate (prev i) = i := by
        constructor
        · intro eq
          rw [eq] at e
          exact p.second.unique old e.symm
        intro eq
        rw [eq] at old
        exact p.second.unique e old.symm
      exact (step _ (p.second.sub e) off same) ▸ e
  ext i j
  constructor
  · intro h
    rw [p.second.unique h (fixMate i)]
    exact chosen i
  intro h
  rw [m.unique h (chosen i)]
  exact fixMate i

end Partner
end FourColor.Augment.Local
