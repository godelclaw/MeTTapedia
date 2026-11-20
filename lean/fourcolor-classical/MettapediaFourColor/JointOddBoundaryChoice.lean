import MettapediaFourColor.CycleBoundaryRepair

/-!
# Coupled boundary choices certified by an odd comparison cycle

Each auxiliary colour must avoid the common hub colour and two observed
exterior colours. Ring slots either observe a retained colour or share an
auxiliary choice. The outer comparison cycle alternates genuine observed
inequalities with pairs controlling auxiliaries. Its coverage condition
retains the same joint exterior field throughout.

If every allowed choice made the ring's forbidden colours constant, each
auxiliary would be forced. Its two exterior neighbours would then use the
two remaining colours. The comparison cycle would be two-coloured, contrary
to its odd length. Thus a compatible nonconstant choice exists, and the
whole ring reconstructs by the greedy cut law. Neither cycle length nor
the auxiliary index type is fixed by the proof.
-/
namespace FourColor.JointOddBoundaryChoice
open SimpleGraph Color

noncomputable section

variable {P : Type*} {n m : ℕ}

def observe (slot : Fin (n + 2) → Color ⊕ P) (choice : P → Color)
    (i : Fin (n + 2)) : Color := (slot i).elim id choice

def Allowed (hub : Color) (boundary : Fin (m + 2) → Color)
    (left right : P → Fin (m + 2)) (choice : P → Color) : Prop :=
  ∀ p, choice p ≠ hub ∧ choice p ≠ boundary (left p) ∧ choice p ≠ boundary (right p)

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

private theorem forced_pair : ∀ a b x y : Color,
    b ≠ a → x ≠ a → y ≠ a →
    (∀ z : Color, z ≠ a → z ≠ x → z ≠ y → z = b) →
    x ≠ b ∧ y ≠ b ∧ x ≠ y := by decide +kernel

theorem nonconstant (hub : Color) (slot : Fin (n + 2) → Color ⊕ P)
    (boundary : Fin (m + 2) → Color) (left right : P → Fin (m + 2))
    (odd : Odd (m + 2))
    (nonzero : ∀ i, boundary i ≠ hub)
    (retained : ∀ i b, slot i = .inl b → b ≠ hub)
    (anchor : ∃ i b, slot i = .inl b)
    (used : ∀ p, ∃ i, slot i = .inr p)
    (link : ∀ i, boundary i ≠ boundary (i + 1) ∨
      ∃ p, left p = i ∧ right p = i + 1)
    (cover : ∀ i, (∃ k b, slot k = .inl b ∧ boundary i ≠ b) ∨
      ∃ p, left p = i ∨ right p = i) :
    ∃ choice : P → Color, Allowed hub boundary left right choice ∧
      ¬ ∀ i, observe slot choice i = observe slot choice 0 := by
  classical
  let initial : P → Color := fun p => Classical.choose
    (fourth hub (boundary (left p)) (boundary (right p)))
  have initial_ok : Allowed hub boundary left right initial := fun p =>
    Classical.choose_spec (fourth hub (boundary (left p)) (boundary (right p)))
  by_contra! stuck
  obtain ⟨anchorIndex, b, atAnchor⟩ := anchor
  have bc : b ≠ hub := retained anchorIndex b atAnchor
  have constant (choice : P → Color) (ok : Allowed hub boundary left right choice)
      (i : Fin (n + 2)) : observe slot choice i = b := by
    have base := stuck choice ok anchorIndex
    have base' : b = observe slot choice 0 := by
      simpa only [observe, atAnchor, Sum.elim_inl, id_eq] using base
    exact (stuck choice ok i).trans base'.symm
  have forced (p : P) : ∀ z : Color, z ≠ hub → z ≠ boundary (left p) →
      z ≠ boundary (right p) → z = b := by
    intro z zh zl zr
    let changed := Function.update initial p z
    have correct : Allowed hub boundary left right changed := by
      intro q
      by_cases same : q = p
      · subst q
        simpa [changed] using And.intro zh (And.intro zl zr)
      · simpa [changed, same] using initial_ok q
    obtain ⟨i, tag⟩ := used p
    have pinned := constant changed correct i
    simpa [observe, tag, changed] using pinned
  have pair (p : P) : boundary (left p) ≠ b ∧ boundary (right p) ≠ b ∧
      boundary (left p) ≠ boundary (right p) :=
    forced_pair hub b _ _ bc (nonzero _) (nonzero _) (forced p)
  have avoid (i : Fin (m + 2)) : boundary i ≠ b := by
    rcases cover i with ⟨k, c, tag, different⟩ | ⟨p, tag | tag⟩
    · have same := constant initial initial_ok k
      have cb : c = b := by simpa only [observe, tag, Sum.elim_inl, id_eq] using same
      exact cb ▸ different
    · exact tag ▸ (pair p).1
    · exact tag ▸ (pair p).2.1
  have proper (i : Fin (m + 2)) : boundary i ≠ boundary (i + 1) := by
    rcases link i with direct | ⟨p, first, second⟩
    · exact direct
    · simpa only [first, second] using (pair p).2.2
  exact CycleBoundaryRepair.not_two_colours odd hub b bc boundary nonzero avoid proper

theorem reconstruct (hub : Color) (slot : Fin (n + 2) → Color ⊕ P)
    (boundary : Fin (m + 2) → Color) (left right : P → Fin (m + 2))
    (odd : Odd (m + 2)) (nonzero : ∀ i, boundary i ≠ hub)
    (retained : ∀ i b, slot i = .inl b → b ≠ hub)
    (anchor : ∃ i b, slot i = .inl b) (used : ∀ p, ∃ i, slot i = .inr p)
    (link : ∀ i, boundary i ≠ boundary (i + 1) ∨
      ∃ p, left p = i ∧ right p = i + 1)
    (cover : ∀ i, (∃ k b, slot k = .inl b ∧ boundary i ≠ b) ∨
      ∃ p, left p = i ∨ right p = i) :
    ∃ choice : P → Color, Allowed hub boundary left right choice ∧
      ∃ C : (cycleGraph (n + 2)).Coloring Color,
        ∀ i, C i ≠ hub ∧ C i ≠ observe slot choice i := by
  obtain ⟨choice, allowed, changes⟩ := nonconstant hub slot boundary left right odd
    nonzero retained anchor used link cover
  have avoids (i : Fin (n + 2)) : observe slot choice i ≠ hub := by
    cases tag : slot i with
    | inl b => simpa only [observe, tag, Sum.elim_inl, id_eq] using retained i b tag
    | inr p => simpa only [observe, tag, Sum.elim_inr] using (allowed p).1
  exact ⟨choice, allowed, CycleBoundaryRepair.nonconstant hub _ avoids changes⟩

end
end FourColor.JointOddBoundaryChoice
