import MettapediaFourColor.LocalPortBridgeCorrection

/-!
# One alternating circuit per block

Replace the first t patterns by their corrected versions. Increasing
t by one changes exactly the eight edges of one alternating circuit,
even when the two neighbouring blocks use different patterns.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

variable (r : Layout K W n)

def plan (t : ℕ) (u : Fin n) : Pattern := if u.val < t then fixed else start

def stage (t : ℕ) := assign r (plan t)

theorem read (f : Fin n → Pattern) (u : Fin n) (a : Fin 36) :
    (assign r f).Adj (r.loc (u,a)) y ↔ y = r.loc (u,(f u).partner a) := by
  constructor
  · rintro ⟨i,j,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (r.loc.injective e)
    rfl
  rintro rfl
  exact pair r f u a

def moved (a : Fin 36) :=
  a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 13 ∨ a = 14 ∨ a = 17 ∨ a = 16 ∨ a = 12

theorem changed (a : Fin 36) : start.partner a ≠ fixed.partner a ↔ moved a := by
  unfold moved
  fin_cases a <;> decide

def delta (u : Fin n) := diff (stage r u.val) (stage r (u.val+1))

theorem inside (u : Fin n) (x y : V) (e : (delta r u).Adj x y) :
    ∃ a, x = r.loc (u,a) ∧ moved a := by
  have off : x ∉ W := e.elim
    (fun h => (valid r (plan u.val)).out h.1)
    (fun h => (valid r (plan (u.val+1))).out h.1)
  obtain ⟨⟨j,a⟩,rfl⟩ := (r.all _).mp off
  have ne : (plan u.val j).partner a ≠ (plan (u.val+1) j).partner a := by
    intro eq
    simp only [delta,diff,stage,sup_adj,sdiff_adj,read,eq] at e
    tauto
  have s : j = u := by
    by_contra diffIndex
    have same : (j.val < u.val) = (j.val < u.val+1) := propext (by omega)
    apply ne
    simp only [plan,same]
  subst j
  refine ⟨a,rfl,(changed a).mp ?_⟩
  simpa [plan] using ne

theorem join (u : Fin n) (a b : Fin 36)
    (h : (b = start.partner a ∧ b ≠ fixed.partner a) ∨
         (b = fixed.partner a ∧ b ≠ start.partner a)) :
    (delta r u).Adj (r.loc (u,a)) (r.loc (u,b)) := by
  simpa [delta,diff,stage,read,plan,r.loc.injective.eq_iff] using h

theorem connected (u : Fin n) (a : Fin 36) (h : moved a) :
    (delta r u).Reachable (r.loc (u,8)) (r.loc (u,a)) := by
  have p := (join r u 8 9 (by decide)).reachable
  have q := p.trans (join r u 9 10 (by decide)).reachable
  have s := q.trans (join r u 10 13 (by decide)).reachable
  have t := s.trans (join r u 13 14 (by decide)).reachable
  have v := t.trans (join r u 14 17 (by decide)).reachable
  have w := v.trans (join r u 17 16 (by decide)).reachable
  have z := w.trans (join r u 16 12 (by decide)).reachable
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .refl _
  · exact p
  · exact q
  · exact s
  · exact t
  · exact v
  · exact w
  exact z

theorem change (u : Fin n) : Step (stage r u.val) (stage r (u.val+1)) := by
  intro i j x y e f
  obtain ⟨a,rfl,h⟩ := inside r u i j e
  obtain ⟨b,rfl,k⟩ := inside r u x y f
  exact (connected r u a h).symm.trans (connected r u b k)

theorem route : Walk K W (first r) (last r) n := by
  have go : ∀ t, t ≤ n → Walk K W (first r) (stage r t) t := by
    intro t ht
    induction t with
    | zero =>
      have base : stage r 0 = first r := by
        unfold stage first
        apply congrArg (assign r)
        funext z
        simp [plan]
      rw [base]
      exact .start (valid r _)
    | succ t ih =>
      exact .next (ih (by omega)) (valid r _) (change r ⟨t,ht⟩)
  have endPt : stage r n = last r := by
    unfold stage last
    apply congrArg (assign r)
    funext j
    simp [plan]
  rw [← endPt]
  exact go _ le_rfl

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
