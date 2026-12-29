import MettapediaFourColor.LocalPortExchangeSink

/-!
# A necessary and sufficient test for single-use exchanges
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q t : W → Ink} {i j r : W} {a : Ink}
  {K : W → Prop}

section
variable [Fintype W]

def unsettled (p q : W → Ink) := Finset.univ.filter fun i => p i ≠ q i

theorem mem_unsettled : i ∈ unsettled p q ↔ p i ≠ q i := by
  simp [unsettled]

private def cone (G : SimpleGraph W) (p q : W → Ink) (i : W) :=
  Finset.univ.filter fun k => ReflTransGen (Arc G p q) i k

private theorem mem_cone : j ∈ cone G p q i ↔ ReflTransGen (Arc G p q) i j := by
  simp [cone]

theorem terminal (proper : Proper G q) (ne : (unsettled p q).Nonempty) :
    ∃ r ∈ unsettled p q, Sink G p q r := by
  obtain ⟨r,h,least⟩ := Finset.exists_min_image (unsettled p q)
    (fun v => (cone G p q v).card) ne
  refine ⟨r,h,fun j path => ?_⟩
  have move : j ∈ unsettled p q := by
    cases path with
    | refl => exact h
    | tail _ e =>
      exact mem_unsettled.mpr fun eq => proper e.2.2.1 (e.2.2.2.trans eq)
  have sub : cone G p q j ⊆ cone G p q r := by
    intro k reach
    exact mem_cone.mpr (path.trans (mem_cone.mp reach))
  have eq := Finset.eq_of_subset_of_card_le sub (least j move)
  exact mem_cone.mp (eq.symm ▸ (show r ∈ cone G p q r from mem_cone.mpr .refl))

theorem Ready.fewer (h : Ready G p q r) (move : p r ≠ q r) :
    (unsettled (flip G p (p r + q r) r) q).card < (unsettled p q).card := by
  apply Finset.card_lt_card
  constructor
  · intro j u
    apply mem_unsettled.mpr
    by_cases v : flip G p (p r + q r) r j = p j
    · exact v.symm.trans_ne (mem_unsettled.mp u)
    exact False.elim (mem_unsettled.mp u ((h.direct move).2 _ trivial v))
  intro sub
  have e := mem_unsettled.mp (sub (mem_unsettled.mpr move))
  apply e
  rw [flip,ite_eq_left (show (chains G p (p r + q r)).Reachable r r from .rfl)]
  exact h r .rfl

private theorem finish {p : W → Ink} (proper : Proper G q) (ok : Reversible G p q (fun _ => True))
    (n : ℕ) (_bound : (unsettled p q).card ≤ n) : Plan G p q (fun _ => True) := by
  by_cases same : p = q
  · subst p
    exact .refl
  have ne : (unsettled p q).Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp same
    exact ⟨_,mem_unsettled.mpr h⟩
  obtain ⟨r,h,s⟩ := terminal proper ne
  have good := s.ready ok
  have step := good.direct (mem_unsettled.mp h)
  exact .head step (finish proper (step.after proper ok) _ le_rfl)
termination_by n
decreasing_by exact lt_of_lt_of_le (good.fewer (mem_unsettled.mp h)) _bound

end

/-- On a finite graph and for a fixed proper destination the cycle
condition is exact. Each intermediate vertex value is either initial
or final and each step is an ordinary whole-component switch. -/
theorem plan_iff [Finite W] (proper : Proper G q) :
    Plan G p q (fun _ => True) ↔ Reversible G p q (fun _ => True) := by
  let := Fintype.ofFinite W
  exact ⟨fun h => h.necessary proper,fun h => finish proper h _ le_rfl⟩

theorem colour_route [Finite W] (start : Proper G p) (target : Proper G q)
    (ok : Reversible G p q (fun _ => True)) :
    Route G p q ∧ ∀ t, Route G p t → Proper G t :=
  ⟨((plan_iff target).mpr ok).route,fun _ => route_proper start⟩

end
end FourColor.Augment.Local.Port.Vertex.Exchange
