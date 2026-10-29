import FourColor.Color
import Mathlib.Tactic

/-!
# Joint colouring of a paired petal path

Two consecutive petals have a common forbidden colour, in addition to the
hub colour. Their right-hand colour equals the preceding colour unless
that preceding colour is forbidden. In that case either remaining colour
can be chosen. Iterating this reset rule constructs the whole path.

The resulting criterion is exact: a path with paired forbidden colours
can join two non-hub end colours precisely when the ends differ or the
final end colour occurs among the forbidden colours. The converse keeps
the same complete colouring, rather than testing marginal possibilities.

This is the direct reconstruction step for the alternating-boundary fan
reducer of C. E. Winn, On Certain Reductions in the Four Color Problem,
Journal of Mathematics and Physics 16 (1937), 159–171, Fig. 1. The
reconstruction statement below has no bound on the number of petal pairs.
Kempe preparation and admissibility of the ambient quotient are separate.
-/

namespace FourColor.FanDominoRepair

open Color

noncomputable section

private theorem fourth : ∀ a b c : Color,
    ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel

private def other (a b c : Color) : Color := Classical.choose (fourth a b c)

private theorem other_spec (a b c : Color) :
    other a b c ≠ a ∧ other a b c ≠ b ∧ other a b c ≠ c :=
  Classical.choose_spec (fourth a b c)

/-- A complete joint colouring of the paired path, including both end edges. -/
structure PathColours {m : ℕ} (hub start finish : Color) (blocked : Fin m → Color)
    (left right : Fin m → Color) : Prop where
  left_hub : ∀ i, left i ≠ hub
  right_hub : ∀ i, right i ≠ hub
  left_blocked : ∀ i, left i ≠ blocked i
  right_blocked : ∀ i, right i ≠ blocked i
  pair : ∀ i, left i ≠ right i
  first : ∀ i, i.val = 0 → start ≠ left i
  next : ∀ i j, i.val + 1 = j.val → right i ≠ left j
  last : ∀ i, i.val + 1 = m → right i ≠ finish

private def step (hub finish q x : Color) : Color :=
  if x = q then other hub q finish else x

private theorem step_hub (hub finish q x : Color) (hx : x ≠ hub) :
    step hub finish q x ≠ hub := by
  by_cases h : x = q
  · simp only [step, ite_eq_left h]
    exact (other_spec _ _ _).1
  · simpa only [step, ite_eq_right h] using hx

private theorem step_blocked (hub finish q x : Color) :
    step hub finish q x ≠ q := by
  by_cases h : x = q
  · simp only [step, ite_eq_left h]
    exact (other_spec _ _ _).2.1
  · simpa only [step, ite_eq_right h] using h

private theorem step_end (hub finish q x : Color) (hx : x ≠ finish) :
    step hub finish q x ≠ finish := by
  by_cases h : x = q
  · simp only [step, ite_eq_left h]
    exact (other_spec _ _ _).2.2
  · simpa only [step, ite_eq_right h] using hx

private theorem step_reset (hub finish x : Color) :
    step hub finish finish x ≠ finish := by
  by_cases h : x = finish
  · simp only [step, ite_eq_left h]
    exact (other_spec _ _ _).2.2
  · simpa only [step, ite_eq_right h] using h

private def state (hub start finish : Color) (blocked : ℕ → Color) : ℕ → Color
  | 0 => start
  | i + 1 => step hub finish (blocked i) (state hub start finish blocked i)

private theorem state_hub (hub start finish : Color) (blocked : ℕ → Color)
    (hs : start ≠ hub) (i : ℕ) : state hub start finish blocked i ≠ hub := by
  induction i with
  | zero => exact hs
  | succ i ih => exact step_hub _ _ _ _ ih

private theorem state_end_of_ne (hub start finish : Color) (blocked : ℕ → Color)
    (hs : start ≠ finish) (i : ℕ) : state hub start finish blocked i ≠ finish := by
  induction i with
  | zero => exact hs
  | succ i ih => exact step_end _ _ _ _ ih

private theorem state_end_after (hub start finish : Color) (blocked : ℕ → Color)
    (k : ℕ) (hk : blocked k = finish) :
    ∀ i, k < i → state hub start finish blocked i ≠ finish := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
      simpa only [state, hk] using
        step_reset hub finish (state hub start finish blocked k)
  | succ i hi ih => exact step_end _ _ _ _ ih

/-- The reset chooses all petals together. No circumference bound or
independently selected intermediate colouring is used. -/
theorem reconstruct {m : ℕ} (hub start finish : Color) (blocked : Fin m → Color)
    (hs : start ≠ hub)
    (good : start ≠ finish ∨ ∃ i, blocked i = finish) :
    ∃ left right, PathColours hub start finish blocked left right := by
  let q : ℕ → Color := fun i => if hi : i < m then blocked ⟨i,hi⟩ else hub
  let s := state hub start finish q
  let right : Fin m → Color := fun i => s (i.val + 1)
  let left : Fin m → Color := fun i => other hub (blocked i) (right i)
  have right_eq (i : Fin m) : right i = step hub finish (blocked i) (s i.val) := by
    simp only [right, s, state, q, dite_eq_left i.isLt]
  have right_ne (i : Fin m) : right i ≠ blocked i := by
    rw [right_eq]
    exact step_blocked _ _ _ _
  have before (i : Fin m) : s i.val ≠ left i := by
    by_cases same : s i.val = blocked i
    · exact same ▸ (other_spec hub (blocked i) (right i)).2.1.symm
    · have fixed : right i = s i.val := by rw [right_eq, step, ite_eq_right same]
      exact fixed ▸ (other_spec hub (blocked i) (right i)).2.2.symm
  refine ⟨left,right,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (other_spec _ _ _).1
  · intro i
    exact state_hub _ _ _ _ hs _
  · intro i
    exact (other_spec _ _ _).2.1
  · exact right_ne
  · intro i
    exact (other_spec _ _ _).2.2
  · intro i hi
    simpa only [hi, s, state] using before i
  · intro i j hij
    simpa only [right, hij] using before j
  · intro i hi
    change s (i.val + 1) ≠ finish
    rw [hi]
    rcases good with diff | ⟨j,hj⟩
    · exact state_end_of_ne _ _ _ _ diff _
    · apply state_end_after hub start finish q j.val
        (by simpa only [q, dite_eq_left j.isLt] using hj)
      exact j.isLt

private theorem pair_forced : ∀ hub a q l r : Color,
    a ≠ hub → q ≠ hub → l ≠ hub → r ≠ hub → l ≠ q → r ≠ q →
    l ≠ r → a ≠ l → a ≠ q → r = a := by
  intro hub a q l r ha hq hl hr hlq hrq hlr hal haq
  by_contra different
  have distinct : [a,hub,q,l,r].Nodup := by
    simp [ha,haq,hal,Ne.symm different,Ne.symm hq,Ne.symm hl,Ne.symm hr,
      Ne.symm hlq,Ne.symm hrq,hlr]
  have size := List.toFinset_card_of_nodup distinct
  have bound := Finset.card_le_univ [a,hub,q,l,r].toFinset
  rw [size] at bound
  have palette : Fintype.card Color = 4 := by decide +kernel
  simp only [List.length_cons,List.length_nil,palette] at bound
  omega

/-- If the start colour never occurs among the forbidden colours, every
right petal is forced to retain it. -/
theorem forced {m : ℕ} (hub a : Color) (blocked left right : Fin m → Color)
    (ha : a ≠ hub) (hq : ∀ i, blocked i ≠ hub)
    (absent : ∀ i, blocked i ≠ a)
    (colours : PathColours hub a a blocked left right) :
    ∀ i, right i = a := by
  have induction (k : ℕ) : ∀ (hk : k < m), right ⟨k,hk⟩ = a := by
    induction k with
    | zero =>
        intro hk
        exact pair_forced hub a _ _ _ ha (hq _) (colours.left_hub _)
          (colours.right_hub _) (colours.left_blocked _) (colours.right_blocked _)
          (colours.pair _) (colours.first _ rfl) (absent _).symm
    | succ k ih =>
        intro hk
        have bound : k < m := by omega
        have prior := colours.next ⟨k,bound⟩ ⟨k+1,hk⟩ rfl
        rw [ih bound] at prior
        exact pair_forced hub a _ _ _ ha (hq _) (colours.left_hub _)
          (colours.right_hub _) (colours.left_blocked _) (colours.right_blocked _)
          (colours.pair _) prior (absent _).symm
  intro i
  exact induction i.val i.isLt

/-- The exact joint criterion for a nonempty paired path. -/
theorem reconstruct_iff {m : ℕ} (positive : 0 < m)
    (hub start finish : Color) (blocked : Fin m → Color)
    (hs : start ≠ hub) (hf : finish ≠ hub) (hq : ∀ i, blocked i ≠ hub) :
    (∃ left right, PathColours hub start finish blocked left right) ↔
      start ≠ finish ∨ ∃ i, blocked i = finish := by
  constructor
  · rintro ⟨left,right,colours⟩
    by_contra bad
    push Not at bad
    obtain ⟨rfl,absent⟩ := bad
    let i : Fin m := ⟨m-1,by omega⟩
    exact colours.last i (by dsimp [i]; omega)
      (forced hub start blocked left right hs hq absent colours i)
  · exact reconstruct hub start finish blocked hs

end
end FourColor.FanDominoRepair
