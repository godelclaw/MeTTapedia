import MettapediaFourColor.LocalPassLaw
import MettapediaFourColor.LocalReversal

/-!
# Unrestricted connectivity at width six

Extend a component label from stable fields to all fields by downhill
turns. Induction on energy settles disagreement between different first
turns. Every single turn then preserves the label.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {s t : V → F2} {x y : V}
  {ok : Region V} {p : Actual G}

def RegionOf (ok : Region V) (p : Actual G) (s : V → F2) :=
  ∃ v : Field G, Cool G s v.val ∧ Walk ok p (root v)

theorem at_rest (v : Field G) : RegionOf ok p v.val ↔ Walk ok p (root v) := by
  refine ⟨?_,fun h => ⟨_,.refl,h⟩⟩
  rintro ⟨w,c,r⟩
  rcases c.cases_head with l|⟨_,⟨i,h,_⟩,_⟩
  · exact (show w = v from Subtype.ext l.symm) ▸ r
  exact (stable.mp v.property i h).elim

variable [Fintype V] [DecidableRel G.Adj] {n : ℕ}

theorem Labels.down (g : Geometry G) (a : Labels G n) (l : Low G n s)
    (c : Cool G s t) : Low G n t ∧ (a.side s ↔ a.side t) := by
  induction c with
  | refl => exact ⟨l,Iff.rfl⟩
  | tail _ d ih =>
    obtain ⟨i,h,rfl⟩ := d
    have m := (drop g h).trans ih.1
    exact ⟨m,ih.2.trans (a.same ih.1 m)⟩

theorem Tests.invariant (g : Geometry G) (test : Tests G ok) (p : Actual G)
    (s : V → F2) (x : V) (hot : Hot G s x) :
    RegionOf ok p s ↔ RegionOf ok p (turn s x) := by
  generalize eq : (edges G s).card = n
  induction n using Nat.strong_induction_on generalizing s x with
  | h n ih =>
    let a : Labels G n := {
      side := RegionOf ok p
      same := by
        intro t i m l
        rcases alternative g t i with e|e
        · exact ih _ m _ _ e rfl
        have z := ih _ l _ _ e rfl
        rw [twice] at z
        exact z.symm }
    constructor
    · rintro ⟨w,c,r⟩
      rcases c.cases_head with l|⟨_,⟨y,d,rfl⟩,k⟩
      · exact (stable.mp w.property x (l ▸ hot)).elim
      have m := (drop g d).trans_eq eq
      have l := (drop g hot).trans_eq eq
      have left : a.side (turn s y) := ⟨w,k,r⟩
      change a.side (turn s x)
      by_contra no
      have h : Pass a (turn s y) (turn s x) y x :=
        ⟨m,l,fun E => no (E.mp left),by rw [twice,twice]⟩
      obtain ⟨u,v,b,e,q⟩ := h.join g test
      have ready : RegionOf ok p u.val := (a.down g m b).2.mp left
      apply no
      apply (a.down g l e).2.mpr
      exact (at_rest v).mpr (((at_rest u).mp ready).trans q)
    · rintro ⟨w,c,r⟩
      exact ⟨w,.head ⟨x,hot,rfl⟩ c,r⟩

theorem Tests.connected (g : Geometry G) (test : Tests G ok) (p q : Actual G) :
    Walk ok p q := by
  classical
  let fill (S : Finset V) := fun i => if i ∈ S then q.val.2 i else p.val.2 i
  have move (s : V → F2) (i : V) : RegionOf ok p s ↔ RegionOf ok p (turn s i) := by
    rcases alternative g s i with k|k
    · exact test.invariant g p s i k
    have e := test.invariant g p _ _ k
    rw [twice] at e
    exact e.symm
  have all (S : Finset V) : RegionOf ok p (fill S) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : fill ∅ = p.val.2 := by ext; simp [fill]
      rw [e]
      exact (at_rest (view p)).mpr (collapse test.unit p)
    | @insert i S k ih =>
      by_cases h : q.val.2 i = p.val.2 i
      · have e : fill (insert i S) = fill S := by
          funext j
          by_cases b : j = i
          · simp [fill,b,h]
          simp [fill,b]
        rwa [e]
      have f : ∀ a b : F2, a ≠ b → a = b+1 := by decide
      have e : fill (insert i S) = turn (fill S) i := by
        funext j
        by_cases b : j = i
        · simp [turn,fill,b,k,f _ _ h]
        simp [turn,fill,b]
      rw [e]
      exact (move _ _).mp ih
  have m := all Finset.univ
  rw [show fill Finset.univ = q.val.2 by funext i; simp [fill]] at m
  exact ((at_rest (view q)).mp m).trans (Walk.rev (collapse test.unit q))

theorem twin_connected (g : Geometry G) (p q : Actual G) : Walk (Twin G) p q :=
  (twin_tests g).connected g p q

theorem six_connected (g : Geometry G) (p q : Actual G) : Walk (Width 6) p q := by
  have h := twin_connected g p q
  induction h with
  | refl => exact .refl
  | tail _ u ih =>
    obtain ⟨E,k,e⟩ := u
    exact .tail ih ⟨E,k.1,e⟩

theorem six_iff (g : Geometry G) (p : Actual G) :
    (∃ q : Actual G, Walk (Width 6) p q ∧ ∀ x, ¬Free q.val.1 x) ↔ TaitColorable G := by
  refine ⟨fun ⟨q,_,h⟩ => terminal
    (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic) q.property h,fun h => ?_⟩
  obtain ⟨q,k⟩ := state_of_tait g h
  exact ⟨q,six_connected g p q,k⟩

end
end FourColor.Augment.Local
