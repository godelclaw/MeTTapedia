import Mettapedia.Combinatorics.WitnessRigidity.ProfileImplication
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitRank

/-!
# Distinct nonempty rows per unit of rank

Restrict attention to rows containing a given column. A code
distinguishing the rows in this restriction may depend on the
chosen column. A representative family of columns gives a global
bound. For a three-colouring cut, either side offers such a code.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Finset DynamicCover Priced SpokeFit Matrix
open scoped Classical

variable {X Y I K : Type*}

noncomputable def rows [Fintype X] (R : X → Y → Prop) :=
  (univ.filter fun x => ∃ y, R x y).image R

theorem mem_rows [Fintype X] {R : X → Y → Prop} {w : Y → Prop} :
    w ∈ rows R ↔ ∃ x, (∃ y, R x y) ∧ R x = w := by simp [rows]

noncomputable def distinct [Fintype X] (R : X → Y → Prop) := (rows R).card

def LocalCode (R : X → Y → Prop) (code : Y → X → I) :=
  ∀ y x x', R x y → R x' y → code y x = code y x' → R x = R x'

section Width
variable [Fintype X] [Fintype Y] [Fintype I] {R : X → Y → Prop} {code : Y → X → I}

theorem distinct_width (ok : LocalCode R code) :
    distinct R ≤ freeWidth (fun y x => R x y) univ * Fintype.card I := by
  let S := fun y x => R x y
  have sm : Small S (fun _ _ => (0 : ℕ)) univ (freeWidth S univ) :=
    width_spec.mp le_rfl _ Subset.rfl
  obtain ⟨d, _, size, cover⟩ := sm
  let dec := fun p : Y × I => fun y => ∃ x, R x p.1 ∧ code p.1 x = p.2 ∧ R x y
  have sub : rows R ⊆ (d ×ˢ univ).image dec := by
    intro w hw
    obtain ⟨x, ⟨y, hy⟩, rfl⟩ := mem_rows.mp hw
    obtain ⟨a, ha, hit, _⟩ := cover y (mem_univ _) x hy
    refine mem_image.mpr ⟨(a, code a x), mem_product.mpr ⟨ha, mem_univ _⟩, ?_⟩
    funext j
    apply propext
    constructor
    · rintro ⟨x', hit', eq, h⟩
      exact (ok a x' x hit' hit eq) ▸ h
    · exact fun h => ⟨x, hit, rfl, h⟩
  unfold distinct
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product, card_univ]
  exact Nat.mul_le_mul_right _ size

theorem distinct_rank [Field K] {M : Matrix X Y K}
    (fit : Fits R M) (ok : LocalCode R code) :
    distinct R ≤ M.rank * Fintype.card I := by
  apply (distinct_width ok).trans
  apply Nat.mul_le_mul_right
  have flip : Fits (fun y x => R x y) Mᵀ := fun y x => fit x y
  rw [← rank_transpose M]
  exact ordered_bound (t := univ) flip (fun _ => (0 : ℕ))

end Width

variable {A B : Type*} (L : (A → Colour) → Prop) (H : (B → Colour) → Prop)
    (G : A → B → Prop)

def Cut (x : A → Colour) (y : B → Colour) :=
  L x ∧ H y ∧ ∀ a b, G a b → x a ≠ y b

/-- At each active left vertex the colour of one fixed right neighbour
excludes one possibility. -/
noncomputable def leftCode (y : B → Colour) (x : A → Colour) (a : A) :=
  if h : ∃ b, G a b then decide (x a = shade (y h.choose) true) else false

theorem left_ok : LocalCode (Cut L H G) (leftCode G) := by
  intro y x x' h h' same
  have eq (a : A) (b : B) (e : G a b) : x a = x' a := by
    have d : ∃ b, G a b := ⟨b, e⟩
    have m := congrFun same a
    simp only [leftCode, dite_eq_left d, decide_eq_decide] at m
    obtain ⟨i, hi⟩ := (shade_range _ _).mp (h.2.2 _ _ d.choose_spec)
    obtain ⟨j, hj⟩ := (shade_range _ _).mp (h'.2.2 _ _ d.choose_spec)
    rw [← hi, ← hj] at m ⊢
    simp only [(shade_inj _).eq_iff] at m
    have ij : i = j := by revert m; cases i <;> cases j <;> decide
    rw [ij]
  funext z
  exact propext ⟨fun p => ⟨h'.1, p.2.1, fun a b e => (eq a b e) ▸ p.2.2 _ _ e⟩,
    fun p => ⟨h.1, p.2.1, fun a b e => (eq a b e).symm ▸ p.2.2 _ _ e⟩⟩

/-- At an active right vertex the set of neighbour colours is a
nonempty subset of the other two colours. -/
def Seen (x : A → Colour) (b : B) (c : Colour) := ∃ a, G a b ∧ x a = c

noncomputable def rightCode (y : B → Colour) (x : A → Colour) (b : B) : Colour :=
  if Seen G x b (shade (y b) true) then
    if Seen G x b (shade (y b) false) then 2 else 1
  else 0

theorem right_ok : LocalCode (Cut L H G) (rightCode G) := by
  intro y x x' h h' same
  have eq (b : B) (c : Colour) : Seen G x b c ↔ Seen G x' b c := by
    have m := congrFun same b
    have nz (a : A) (e : G a b) := h.2.2 a b e
    have nz' (a : A) (e : G a b) := h'.2.2 a b e
    have close (w : A → Colour) (p : ∀ a, G a b → w a ≠ y b) :
        Seen G w b (shade (y b) true) ∨ Seen G w b (shade (y b) false) ↔ ∃ a, G a b := by
      constructor
      · rintro (⟨a, e, _⟩ | ⟨a, e, _⟩) <;> exact ⟨a, e⟩
      · rintro ⟨a, e⟩
        obtain ⟨i, hi⟩ := (shade_range _ _).mp (p a e)
        cases i
        · exact .inr ⟨a, e, hi.symm⟩
        · exact .inl ⟨a, e, hi.symm⟩
    by_cases v : c = y b
    · subst c
      exact iff_of_false (fun ⟨a, e, he⟩ => nz a e he) (fun ⟨a, e, he⟩ => nz' a e he)
    obtain ⟨i, hi⟩ := (shade_range _ _).mp v
    rw [← hi]
    have both := (close x nz).trans (close x' nz').symm
    unfold rightCode at m
    cases i <;> split_ifs at m <;> try contradiction
    all_goals tauto
  have accept (w : A → Colour) (z : B → Colour) :
      (∀ a b, G a b → w a ≠ z b) ↔ ∀ b, ¬ Seen G w b (z b) :=
    ⟨fun p b ⟨a, e, k⟩ => p a b e k, fun p a b e k => p b ⟨a, e, k⟩⟩
  funext z
  simp only [Cut, h.1, h'.1, accept, eq]

theorem cut_bound [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]
    {M : Matrix (A → Colour) (B → Colour) K} (fit : Fits (Cut L H G) M) :
    distinct (Cut L H G) ≤ M.rank * min (2^Fintype.card A) (3^Fintype.card B) := by
  rcases le_total (2^Fintype.card A) (3^Fintype.card B) with le | le
  · rw [min_eq_left le]
    simpa [Fintype.card_fun] using distinct_rank fit (left_ok L H G)
  · rw [min_eq_right le]
    simpa [Fintype.card_fun] using distinct_rank fit (right_ok L H G)

end Mettapedia.Combinatorics.WitnessRigidity.Profile
