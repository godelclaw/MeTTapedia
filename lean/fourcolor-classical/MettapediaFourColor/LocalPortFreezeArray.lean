import MettapediaFourColor.LocalVertexKempe

/-!
# A barrier to arbitrary sequences of small recolourings

If one row stays fixed, changing a site in an adjoining row forces
its successor in the same row to change too. Thus an update either
leaves the array untouched, changes a whole row, or meets every row.
Only the indicated edges must stay proper.
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation

variable {W I J A : Type} {G : SimpleGraph W} {p q r : W → A}
  {z : J → I → W} {next : I → I} {near : J → J → Prop}

def Done (G : SimpleGraph W) (p : W → A) :=
  ∀ ⦃i j⦄, G.Adj i j → p i ≠ p j

def Same (z : J → I → W) (p q : W → A) := ∀ j i, p (z j i) = q (z j i)

structure Array (G : SimpleGraph W) (p : W → A)
    (z : J → I → W) (next : I → I) (near : J → J → Prop) : Prop where
  separate : ∀ ⦃j i k l⦄, z j i = z k l → j = k ∧ i = l
  ring : ∀ i l, ReflTransGen (fun u v => next u = v) i l
  rows : ∀ j k, ReflTransGen near j k
  edge : ∀ j i, G.Adj (z j i) (z j (next i))
  force : ∀ ⦃j k⦄, near j k → ∀ i a, a ≠ p (z j i) →
    a = p (z j (next i)) ∨ ∃ l, G.Adj (z j i) (z k l) ∧ a = p (z k l)

namespace Array

variable (d : Array G p z next near)
include d

theorem row (ok : Done G q) {j k : J} (e : near j k)
    (h : ∀ i, p (z k i) = q (z k i)) {i : I} (n : p (z j i) ≠ q (z j i)) :
    ∀ l, p (z j l) ≠ q (z j l) := by
  intro l
  induction d.ring i l with
  | refl => exact n
  | @tail a b _ step ih =>
    change next a = b at step
    subst b
    rcases d.force e a _ (Ne.symm ih) with u|⟨t,f,v⟩
    · exact fun g => ok (d.edge j a) (u.trans g)
    exact (ok f (v.trans (h t))).elim

/-- A changed row propagates in either direction when the row
relation contains both directions. -/
theorem spread (ok : Done G q) (small : ∀ j, ∃ i, p (z j i) = q (z j i))
    {j : J} (h : ∃ i, p (z j i) ≠ q (z j i)) : ∀ k, ∃ i, p (z k i) ≠ q (z k i) := by
  intro k
  induction d.rows j k with
  | refl => exact h
  | @tail l t _ step ih =>
    obtain ⟨i,u⟩ := ih
    obtain ⟨w,v⟩ := small l
    by_contra nf
    push Not at nf
    exact d.row ok step nf u w v

/-- No bound on the number of vertices changed outside this array. -/
theorem dichotomy (ok : Done G q) (diff : ¬ Same z p q) :
    (∃ j, ∀ i, p (z j i) ≠ q (z j i)) ∨ ∀ j, ∃ i, p (z j i) ≠ q (z j i) := by
  by_cases full : ∃ j, ∀ i, p (z j i) ≠ q (z j i)
  · exact .inl full
  unfold Same at diff
  push Not at diff full
  obtain ⟨j,i,u⟩ := diff
  exact .inr (d.spread ok full ⟨i,u⟩)

theorem bound [Fintype I] [Fintype J] (ok : Done G q) (diff : ¬ Same z p q)
    (S : Finset W) (covers : ∀ j i, p (z j i) ≠ q (z j i) → z j i ∈ S) :
    min (Fintype.card I) (Fintype.card J) ≤ S.card := by
  rcases d.dichotomy ok diff with ⟨j,h⟩|h
  · have inj : Function.Injective (z j) := fun _ _ e => (d.separate e).2
    refine le_trans (min_le_left _ _) ?_
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (z j) (fun i _ => covers _ _ (h i)) inj.injOn
  choose i m using h
  have inj : Function.Injective (fun j => z j (i j)) := fun _ _ e => (d.separate e).1
  refine le_trans (min_le_right _ _) ?_
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn _ (fun j _ => covers _ _ (m j)) inj.injOn

end Array

/-- A move may change disconnected sites together. The destination
must respect the edges. -/
def Budget (G : SimpleGraph W) (n : ℕ) (p q : W → A) :=
  Done G q ∧ ∃ S : Finset W, S.card ≤ n ∧ ∀ i, p i ≠ q i → i ∈ S

theorem history [Fintype I] [Fintype J] {n : ℕ} (d : Array G p z next near)
    (width : n < Fintype.card I) (height : n < Fintype.card J)
    (initial : Same z p r) (steps : ReflTransGen (Budget G n) r q) : Same z p q := by
  induction steps with
  | refl => exact initial
  | @tail u v _ step ih =>
    obtain ⟨ok,S,w,h⟩ := step
    by_contra diff
    have le := d.bound ok diff S (fun j i m => h _ (fun e => m ((ih j i).trans e)))
    exact (not_lt_of_ge (le.trans w)) (lt_min width height)

end FourColor.Augment.Local.Port.Vertex.Freeze
