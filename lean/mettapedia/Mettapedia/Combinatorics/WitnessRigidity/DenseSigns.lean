import Mettapedia.Combinatorics.WitnessRigidity.ConnectedSigns
import Mettapedia.Combinatorics.WitnessRigidity.Compile

/-!
# Compatibility of signs on overlapping affine cubes

A legal binary column extends simultaneously across all safe cubes.
Two minimum distances turn this into a test with erasures and errors.
It can detect an obstruction at a point absent from the support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace SignCode

universe u

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Finset ι → K} {v : Live g → B} {w : Finset ι → B}
  {p : Finset I → Finset ι} {q : Finset J → Finset ι}
  {a : Finset I → B} {b : Finset J → B}

/-- A single total Boolean function whose restrictions to all safe
affine cubes are binary affine. Values outside those cubes are immaterial. -/
def Coherent (g : Finset ι → K) (w : Finset ι → B) : Prop :=
  ∀ {D : Type u} [Fintype D] [DecidableEq D] (c : Finset D → Finset ι),
    AffineBits K c → (∀ y, Safe g (c y)) → LinearForm (fun y => w (c y))

omit [Fintype I] in
theorem binary_on_cube {h : Finset I → K} (l : LinearForm h)
    (t : ∀ y, h y = 0 ∨ h y = 1) : LinearForm (fun y => indexBit (h y)) := by
  refine ⟨indexBit (h ∅),fun i => indexBit (slope h i),?_⟩
  intro z
  induction z using Finset.induction_on with
  | empty => simp
  | @insert i z n ih =>
    dsimp only at ih ⊢
    rw [slope_binary l n (t z) (t _),ih,sum_insert n]
    ring

omit [DecidableEq K] in
theorem coherent_extension (e : v ∈ Submodule.span B (library g)) :
    ∃ w, (∀ x : Live g, w x.val = v x) ∧ Coherent.{u} g w := by
  classical
  have z : ∃ w, (∀ x : Live g, w x.val = (0 : Live g → B) x) ∧ Coherent.{u} g w :=
    ⟨fun _ => 0,fun _ => rfl,fun _ _ _ => LinearForm.const _⟩
  induction e using Submodule.span_induction with
  | mem v l =>
    obtain ⟨h,lh,t⟩ := l
    have hb (x : Live g) : h x = 0 ∨ h x = 1 := by rw [t]; unfold liftBit; split <;> simp
    refine ⟨fun x => indexBit (h x),?_,?_⟩
    · intro x
      dsimp only
      rw [t]
      rcases bit_cases (v x) with a|a <;> simp [a,indexBit,liftBit]
    intro D _ _ c hc s
    exact binary_on_cube (lh.comp hc) (fun y => s y h lh hb)
  | zero => exact z
  | add _ _ _ _ s t =>
    obtain ⟨w,ew,hw⟩ := s
    obtain ⟨u,eu,hu⟩ := t
    exact ⟨w+u,fun x => by rw [Pi.add_apply,Pi.add_apply,ew,eu],
      fun c l s => (hw c l s).add (hu c l s)⟩
  | smul a _ _ s =>
    rcases bit_cases a with h|h
    · simpa only [h,zero_smul] using z
    simpa only [h,one_smul] using s

theorem small_error {h : Finset I → K} {d : ℕ} (l : Cost h d)
    {E : Finset (Finset I)} (m : 2^d * E.card < 2^Fintype.card I)
    (s : ∀ y, h y ≠ 0 → y ∈ E) (x : Finset I) : h x = 0 := by
  by_contra n
  have p : 0 < weight h := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have r : weight h ≤ E.card :=
    card_le_card fun y e => s y (mem_filter.mp e).2
  have := lt_of_le_of_lt (Nat.mul_le_mul_left _ r) m
  have := l.degree.gap
  omega

/-- Missing less than one quarter forces every legal reading to stay
Boolean on the whole parameter cube. The map need not be injective. -/
theorem dense_safe (l : AffineBits K p)
    (m : 4 * (univ.filter fun y => g (p y) = 0).card < 2^Fintype.card I)
    (x : Finset I) : Safe g (p x) := by
  intro h lh t
  have a := lh.comp l
  have e := small_error (a.cost.mul (a.sub (LinearForm.const 1)).cost) m (by
    intro y n
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra u
    rcases t ⟨p y,u⟩ with r|r <;> simp at r <;> simp [r] at n) x
  simpa [sub_eq_zero] using e

/-- A binary affine guess is tested on all parameter words, counting
both absent witnesses and disagreements as errors. -/
structure Predicts (g : Finset ι → K) (p : Finset I → Finset ι)
    (a : Finset I → B) : Prop where
  chart : AffineBits K p
  linear : LinearForm a
  majority : 2 * (univ.filter fun y => g (p y) = 0 ∨
    (if g (p y) = 1 then (0:B) else 1) ≠ a y).card < 2^Fintype.card I

omit [Fintype ι] in
theorem Predicts.forced (t : Predicts g p a) (l : Coherent.{u} g w)
    (e : ∀ x : Live g, w x.val = target g x) (s : ∀ y, Safe g (p y))
    (x : Finset I) : w (p x) = a x := by
  apply sub_eq_zero.mp
  apply small_error ((l p t.chart s).sub t.linear).cost t.majority _ x
  intro y n
  apply mem_filter.mpr
  refine ⟨mem_univ _,or_iff_not_imp_left.mpr ?_⟩
  intro m r
  exact n (sub_eq_zero.mpr ((e ⟨p y,m⟩).trans r))

theorem overlap (e : Checks (library g) (target g))
    (t : Predicts g p a) (s : Predicts g q b)
    (h : ∀ y, Safe g (p y)) (k : ∀ z, Safe g (q z))
    {y : Finset I} {z : Finset J} (r : p y = q z) : a y = b z := by
  obtain ⟨w,ew,l⟩ := coherent_extension (checks_iff.mp e)
  rw [← t.forced l ew h y,← s.forced l ew k z,r]

/-- An intersection may consist entirely of missing points. Every
realization still has to reconcile the majority predictions there. -/
theorem Realizes.dense_overlap {D : Type*} [Fintype D] [DecidableEq D]
    {f : Finset D → K} {u : Finset ι → Finset D} {v : Finset D → Finset ι}
    (e : Realizes g f v u) (odd : (2:K) ≠ 0)
    (t : Predicts g p a) (s : Predicts g q b)
    (m : 4 * (univ.filter fun y => g (p y) = 0).card < 2^Fintype.card I)
    (n : 4 * (univ.filter fun z => g (q z) = 0).card < 2^Fintype.card J)
    {y : Finset I} {z : Finset J} (r : p y = q z) : a y = b z :=
  overlap (e.checks odd) t s (dense_safe t.chart m) (dense_safe s.chart n) r

end SignCode

end Mettapedia.Combinatorics.WitnessRigidity
