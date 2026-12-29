import MettapediaFourColor.LocalPortExchangeWait

/-!
# A sink in the dependency graph is a whole exchange
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q t : W → Ink} {i j r : W} {a : Ink}
  {K : W → Prop}

abbrev Arc (G : SimpleGraph W) (p q : W → Ink) := Wait G p q (fun _ => True)

def Sink (G : SimpleGraph W) (p q : W → Ink) (r : W) :=
  ∀ j, ReflTransGen (Arc G p q) r j → ReflTransGen (Arc G p q) j r

def Ready (G : SimpleGraph W) (p q : W → Ink) (r : W) :=
  let a := p r + q r
  ∀ j, (chains G p a).Reachable r j → p j + a = q j

theorem Sink.ready (s : Sink G p q r) (ok : Reversible G p q (fun _ => True)) :
    Ready G p q r := by
  let a := p r + q r
  have grow (j : W) (path : (chains G p a).Reachable r j) :
      ReflTransGen (Arc G p q) r j ∧ p j + a = q j := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl =>
      refine ⟨.refl,?_⟩
      rw [show a = p r + q r from rfl,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
    | @tail i j _ e ih =>
      have w : Arc G p q i j := by
        refine ⟨trivial,trivial,e.1,?_⟩
        rw [← ih.2,← e.2,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
      have path := ih.1.tail w
      refine ⟨path,?_⟩
      rw [ok w ((s j path).trans ih.1),←e.2,add_comm (p i),←add_assoc,
        (ink_zero _ _).mpr rfl,zero_add]
  exact fun j h => (grow j h).2

theorem Ready.direct (h : Ready G p q r) (move : p r ≠ q r) :
    Direct G q (fun _ => True) p (flip G p (p r + q r) r) := by
  have nz : p r + q r ≠ 0 := (ink_zero _ _).not.mpr move
  refine ⟨⟨_,nz,r,rfl⟩,?_⟩
  intro i _ ne
  have see := (switch_iff nz).mp ne
  rw [flip,ite_eq_left see]
  exact h i see

/-- All remaining requests were present before the exchange, since
a settled vertex can no longer be requested by a neighbour. -/
theorem Direct.sub (s : Direct G q K p t) (proper : Proper G q)
    (w : Wait G t q K i j) : Wait G p q K i j := by
  have e : t j = p j := by
    by_contra n
    exact proper w.2.2.1 (w.2.2.2.trans (s.2 j w.2.1 n))
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.trans e⟩

theorem Direct.after (s : Direct G q K p t) (proper : Proper G q)
    (ok : Reversible G p q K) : Reversible G t q K := by
  have old {i j} (path : ReflTransGen (Wait G t q K) i j) :
      ReflTransGen (Wait G p q K) i j := by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (s.sub proper e)
  intro i j w path
  have eq := ok (s.sub proper w) (old path)
  by_cases e : t i = p i
  · exact eq.trans e.symm
  have hit := (s.follow (s.sub proper w) e).1
  exact False.elim (proper w.2.2.1 (w.2.2.2.trans (s.2 j w.2.1 hit)))

end
end FourColor.Augment.Local.Port.Vertex.Exchange
