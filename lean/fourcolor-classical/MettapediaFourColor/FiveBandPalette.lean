import MettapediaFourColor.FiveCylinderAllRows

/-!
# Colour costs of a triangular band of circumference five

Read one common palette across both rows. A band omitting the fourth
colour would transport its lower word by a period of three, incompatible
with circumference five. The adjoining pole costs one more occurrence.
-/

namespace FourColor.FiveBandPalette
open FiveCylinder
abbrev Word := Column → Fin 4
def unitCost (x : Fin 4) : ℕ := if x = 3 then 1 else 0
def cost (a : Word) : ℕ := ∑ i, unitCost (a i)
def rim (a : Word) : Prop := ∀ i, a i ≠ a (i+1)
def joins (a b : Word) : Prop :=
  rim a ∧ rim b ∧ ∀ i, b i ≠ a i ∧ b i ≠ a (i+1)
def cap (p : Fin 4) (a : Word) : Prop := ∀ i, p ≠ a i

private theorem opposite : ∀ a b x y : Fin 4,
    a ≠ 3 → b ≠ 3 → x ≠ 3 → y ≠ 3 → a ≠ b →
    x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  intros
  omega

theorem rotate_cost (a : Word) (j : Column) : cost (fun i => a (i+j)) = cost a :=
  Equiv.sum_comp (Equiv.addRight j) (fun i => unitCost (a i))

theorem flipped {a b : Word} (h : joins a b) : joins b (fun i => a (i+1)) :=
  ⟨h.2.1, fun i => h.1 (i+1), fun i => ⟨(h.2.2 i).2.symm,(h.2.2 (i+1)).1.symm⟩⟩

private theorem omit_of_zero {a : Word} (zero : cost a = 0) (i : Column) : a i ≠ 3 := by
  intro e
  have le : unitCost (a i) ≤ cost a :=
    Finset.single_le_sum (f := fun j => unitCost (a j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  simp [zero,e,unitCost] at le

private theorem stride {a b : Word} (h : joins a b) (lo : ∀ i, a i ≠ 3)
    (hi : ∀ i, b i ≠ 3) (i : Column) : a i = b (i+1) :=
  opposite _ _ _ _ (lo (i+1)) (hi i) (lo i) (hi (i+1)) (h.2.2 i).2.symm
    (h.1 i) (h.2.2 i).1.symm (h.2.2 (i+1)).1 (h.2.1 i).symm

theorem band_cost {a b : Word} (h : joins a b) : 1 ≤ cost a + cost b := by
  by_contra! small
  have lo := omit_of_zero (a := a) (by omega)
  have hi := omit_of_zero (a := b) (by omega)
  have period (i : Column) : a i = a (i+1+1+1) :=
    (stride h lo hi i).trans (stride (flipped h) hi (fun j => lo (j+1)) (i+1))
  exact h.1 0 ((period 0).trans (period 3))

private theorem pole_hit {a : Word} {p : Fin 4} (r : rim a) (pole : cap p a)
    (off : p ≠ 3) : 1 ≤ cost a := by
  by_contra! small
  have free := omit_of_zero (a := a) (by omega)
  have same (i : Column) : a i = a (i+1+1) :=
    opposite _ _ _ _ off (free (i+1)) (free i) (free (i+1+1)) (pole _)
      (pole i).symm (r i) (pole _).symm (r (i+1)).symm
  exact r 4 ((same 0).trans (same 2)).symm

private theorem next_free {a : Word} (one : cost a = 1) {i : Column} (on : a i = 3) :
    a (i+1) ≠ 3 ∧ a (i+1+1) ≠ 3 ∧ a (i+1+1+1) ≠ 3 := by
  rw [← rotate_cost a i] at one
  have parts : cost (fun j => a (j+i)) =
      unitCost (a i) + unitCost (a (i+1)) + unitCost (a (i+1+1)) +
        unitCost (a (i+1+1+1)) + unitCost (a (i+1+1+1+1)) := by
    fin_cases i <;> simp only [cost,Column,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,add_assoc] <;> rfl
  rw [parts,on] at one
  simp only [unitCost,ite_true] at one
  split_ifs at one <;> simp_all

theorem end_cost {a b : Word} {p : Fin 4} (h : joins a b) (pole : cap p a) :
    2 ≤ unitCost p + cost a + cost b := by
  have band := band_cost h
  by_cases on : p = 3
  · rw [on]; simp only [unitCost,ite_true]; omega
  have hit := pole_hit h.1 pole on
  by_contra! small
  have hi := omit_of_zero (a := b) (by omega)
  obtain ⟨i,here⟩ : ∃ i, a i = 3 := by
    by_contra! none
    simp [cost,unitCost,none] at hit
  obtain ⟨u,v,w⟩ := next_free (a := a) (by omega) here
  have equal (j) (f : a j ≠ 3) (g : a (j+1) ≠ 3) : b j = p :=
    opposite _ _ _ _ f g (hi j) on (h.1 j) (h.2.2 j).1 (h.2.2 j).2 (pole _) (pole _)
  exact h.2.1 (i+1) ((equal _ u v).trans (equal _ v w).symm)

theorem other_end_cost {a b : Word} {p : Fin 4} (h : joins a b) (pole : cap p b) :
    2 ≤ unitCost p + cost b + cost a := by
  simpa only [rotate_cost] using end_cost (flipped h) pole

theorem pole_cost {a : Word} {p : Fin 4} (r : rim a) (pole : cap p a) :
    1 ≤ unitCost p + cost a := by
  by_cases hit : p = 3
  · simp [hit,unitCost]
  · have := pole_hit r pole hit
    omega

/-- Two rows with both poles form the icosahedral base. -/
theorem both_cost {a b : Word} {p q : Fin 4} (h : joins a b) (top : cap p a) (bot : cap q b) :
    3 ≤ cost a + cost b + (unitCost p + unitCost q) := by
  have up := end_cost h top
  have down := other_end_cost h bot
  by_contra! small
  have nop : p ≠ 3 := by intro e; rw [e,show unitCost 3 = 1 from rfl] at small; omega
  have noq : q ≠ 3 := by intro e; rw [e,show unitCost 3 = 1 from rfl] at small; omega
  have ca := pole_hit h.1 top nop
  have cb := pole_hit h.2.1 bot noq
  obtain ⟨i,here⟩ : ∃ i, a i = 3 := by
    by_contra! none
    simp [cost,unitCost,none] at ca
  obtain ⟨u,v,w⟩ := next_free (a := a) (by omega) here
  have alt (j) (f : a j ≠ 3) (g : a (j+1) ≠ 3) : b j = p ∨ b j = 3 := by
    by_cases hit : b j = 3
    · exact Or.inr hit
    exact Or.inl (opposite _ _ _ _ f g hit nop (h.1 j) (h.2.2 j).1 (h.2.2 j).2 (top _) (top _))
  have a₁ := alt _ u v
  have a₂ := alt _ v w
  have a₃ := alt _ w (by
    intro eq
    exact h.1 (i+1+1+1+1) (eq.trans (by
      rw [show i+1+1+1+1+1 = i by fin_cases i <;> rfl,here])))
  have first : b (i+1) = p := by
    rcases a₁ with e | e
    · exact e
    have mid : b (i+1+1) = p :=
      a₂.resolve_right (fun k => h.2.1 _ (e.trans k.symm))
    exact a₃.elim (fun k => (h.2.1 _ (mid.trans k.symm)).elim)
      (fun k => ((next_free (a := b) (by omega) e).2.1 k).elim)
  have last : b (i+1+1+1) = p :=
    a₃.resolve_right fun k => h.2.1 (i+1+1)
      ((a₂.resolve_left fun l => h.2.1 (i+1) (first.trans l.symm)).trans k.symm)
  have after : i+1+1+1+1+1 = i := by fin_cases i <;> rfl
  have tail : b (i+1+1+1+1) ≠ 3 := by
    have e := (h.2.2 (i+1+1+1+1)).2
    rwa [after,here] at e
  have eq := opposite p q (b (i+1+1+1+1)) (b i) nop noq tail
    (fun e => (h.2.2 i).1 (e.trans here.symm))
    (fun e => bot (i+1) (e.symm.trans first.symm))
    (fun e => h.2.1 (i+1+1+1) (last.trans e.symm)) (bot _).symm
    (fun e => h.2.1 i (e.trans first.symm)) (bot _).symm
  exact h.2.1 (i+1+1+1+1) (by rwa [after])

end FourColor.FiveBandPalette
