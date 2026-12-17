import MettapediaFourColor.LocalShadowMove

/-!
# List constraints with shared boundary choices

A proposed order of vertex splits carries no solutions. At each split
the four branches refer to the same previous choices. A skipped branch
must already be excluded. Along a forced path the very same subtree
may serve all four branches.
-/
namespace FourColor.Augment.Local.Palette

abbrev Dye := Fin 4
abbrev Ban := Dye → ℕ
abbrev Net (n : ℕ) := Fin n → ℕ

variable {n : ℕ} {g : Net n} {p : Fin n → Dye}

def Valid (g : Net n) (p : Fin n → Dye) : Prop :=
  ∀ i j, (g i).testBit j.val = true → p i ≠ p j

def Meets (b : Ban) (p : Fin n → Dye) : Prop :=
  ∀ i, (b (p i)).testBit i.val = false

def add (b : Ban) (c : Dye) (m : ℕ) : Ban :=
  fun d => if d = c then b d ||| m else b d

theorem retain {b : Ban} (a : Valid g p) (e : Meets b p) (i : Fin n) :
    Meets (add b (p i) (g i)) p := by
  intro j
  unfold add
  split
  · rw [Nat.testBit_or,e j]
    exact Bool.eq_false_iff.mpr (fun k => a i j k (by symm; assumption))
  exact e j

inductive Plan (n : ℕ)
  | empty
  | ask (i : Fin n) (k : Dye → Plan n)

def test (g : Net n) : Plan n → Ban → Bool
  | .empty, _ => false
  | .ask i k, b =>
    (List.finRange 4).all fun c =>
      (b c).testBit i.val || test g (k c) (add b c (g i))

theorem exclude (a : Valid g p) (t : Plan n) (b : Ban) (sat : Meets b p) :
    test g t b ≠ true := by
  induction t generalizing b with
  | empty => exact Bool.false_ne_true
  | ask i k ih =>
    rw [test,Ne,List.all_eq_true]
    intro h
    have d := h (p i) (List.mem_finRange _)
    rw [sat i,Bool.false_or] at d
    exact ih _ _ (retain a sat i) d

def chain (is : List (Fin n)) (t : Plan n) :=
  is.foldr (fun i z => Plan.ask i (fun _ => z)) t

def splitAt (i : Fin n) (u v w z : Plan n) :=
  Plan.ask i fun c => if c = 0 then u else if c = 1 then v else if c = 2 then w else z

/-- After any global renaming, every solution agrees with the old
assignment at some exterior site. -/
theorem hit {b : Ban} (t : Plan n) (proof : test g t b = true)
    (E : Fin n → Prop) (old : Fin n → Dye)
    (decode : ∀ i c, (b c).testBit i.val = true → E i ∧ old i = c)
    (a : Valid g p) (r : Equiv.Perm Dye) :
    ∃ i, E i ∧ p i = r (old i) := by
  by_contra! h
  have v : Valid g (r.symm ∘ p) := fun i j s e => a i j s (r.symm.injective e)
  apply exclude v t b _ proof
  intro i
  apply Bool.eq_false_iff.mpr
  intro w
  exact h i (decode i _ w).1 ((r.eq_symm_apply.mp (decode i _ w).2).symm)

end FourColor.Augment.Local.Palette
