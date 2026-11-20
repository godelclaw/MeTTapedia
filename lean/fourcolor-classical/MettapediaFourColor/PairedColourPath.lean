import MettapediaFourColor.ThreeColourPathRelation

/-!
# Exact path relations through repeated pairs of omitted colours

A pair of consecutive equal lists preserves every unequal endpoint pair.
A diagonal endpoint pair is possible exactly when that colour occurs among
the omitted pairs. This is uniform in the number and order of the pairs.
The existing exact three-colour path relation supplies actual witnesses.
-/
namespace FourColor.PairedColourPath
open ThreeColourPathRelation

def word : List Palette → List Palette
  | [] => []
  | b :: bs => b :: b :: word bs

private theorem pair_step : ∀ hit : Palette → Bool, ∀ d a b : Palette,
    (∃ x y : Palette, x ≠ a ∧ x ≠ d ∧ y ≠ x ∧ y ≠ d ∧
      (y ≠ b ∨ hit y = true)) ↔ a ≠ b ∨ a = d ∨ hit a = true := by
  decide +kernel

theorem exact (bs : List Palette) (a b : Palette) :
    Feasible (word bs) a b ↔ a ≠ b ∨ a ∈ bs := by
  induction bs generalizing a with
  | nil => simp [word, Feasible]
  | cons d bs ih =>
    simp only [word, Feasible, ih]
    have finite := pair_step (fun p => decide (p ∈ bs)) d a b
    simpa only [decide_eq_true_eq, List.mem_cons, exists_and_left] using finite

private theorem initial_step : ∀ hit : Palette → Bool, ∀ z s b : Palette,
    (∃ x : Palette, x ≠ s ∧ x ≠ z ∧ (x ≠ b ∨ hit x = true)) ↔
      z = s ∨ b ≠ third s z ∨ hit (third s z) = true := by
  decide +kernel

theorem after_initial (bs : List Palette) (z s b : Palette) :
    Feasible (z :: word bs) s b ↔ z = s ∨ b ≠ third s z ∨ third s z ∈ bs := by
  simp only [Feasible, exact]
  have finite := initial_step (fun p => decide (p ∈ bs)) z s b
  simpa only [decide_eq_true_eq] using finite

def BlockedPair (r : Shape) (x : Palette) : Prop :=
  ∀ a b : Palette, a ≠ x → b ≠ x → a ≠ b → ¬ Allows r a b

instance (r : Shape) (x : Palette) : Decidable (BlockedPair r x) := by
  unfold BlockedPair
  infer_instance

private theorem prepend_pair_origin : ∀ r : Shape, ∀ b u v : Palette, ∀ flag : Bool,
    Valid r → prepend b r = .pair u v flag → b ≠ u ∧ b ≠ v ∧
      (r = .edge ∨ ∃ previous : Bool, r = .pair u v previous) := by
  decide +kernel

theorem summary_pair_members (bs : List Palette) (u v : Palette) (flag : Bool)
    (shape : summary bs = .pair u v flag) : ∀ b ∈ bs, b ≠ u ∧ b ≠ v := by
  induction bs generalizing flag with
  | nil => cases shape
  | cons c bs ih =>
    obtain ⟨cu, cv, previous⟩ := prepend_pair_origin (summary bs) c u v flag
      (summary_valid bs) shape
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨cu, cv⟩
    · rcases previous with edge | ⟨previous, same⟩
      · cases bs with
        | nil => simp at member
        | cons d ds => exact (summary_nonedge d ds edge).elim
      · exact ih previous same b member

theorem endpoint_lock : ∀ r : Shape, Valid r → ∀ x y : Palette, ∀ flexible : Bool,
    (¬ ∃ a b : Palette, a ≠ b ∧ a ≠ x ∧
      (b ≠ y ∨ flexible = true) ∧ Allows r a b) →
      x = y ∧ flexible = false ∧ BlockedPair r x := by
  decide +kernel

private theorem support_pin : ∀ r : Shape, ∀ x l : Palette, Valid r →
    (∀ u v : Palette, ∀ flag : Bool, r = .pair u v flag → l ≠ u ∧ l ≠ v) →
      BlockedPair r x → l = x := by decide +kernel

theorem blocked_member (bs : List Palette) (x l : Palette) (member : l ∈ bs)
    (blocked : BlockedPair (summary bs) x) : l = x :=
  support_pin _ x l (summary_valid bs)
    (fun u v flag shape => summary_pair_members bs u v flag shape l member) blocked

end FourColor.PairedColourPath
