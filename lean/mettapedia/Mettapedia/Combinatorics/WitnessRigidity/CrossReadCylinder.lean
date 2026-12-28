import Mettapedia.Combinatorics.WitnessRigidity.CrossReadMatching

/-!
# Prices paid by deterministic transcripts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}
variable {m : Bits I → ℝ} {S T : Finset I}

def Agrees (x y : Bits I) (S : Finset I) := ∀ i ∈ S, y i = x i

def cyl (m : Bits I → ℝ) (x : Bits I) (S : Finset I) :=
  ∑ y, if Agrees x y S then m y else 0

def output (m : Bits I → ℝ) (p : Bits I → A) (a : A) :=
  ∑ y, if p y = a then m y else 0

def Determines (L : Reader I A) (p : Bits I → A) (w : Bits I → ℝ) :=
  ∀ x, w x ≠ 0 → ∀ y, Fits L (p x) y → p y = p x

omit [Fintype I] [Fintype A] [Fintype B] in
theorem Fits.agrees (h : Fits L a x) (h' : Fits L a y) :
    Agrees x y (L.reads a) := fun _ hi => (h' _ hi).trans (h _ hi).symm

omit [Fintype A] [Fintype B] in
theorem cyl_pos (hm : Distribution m) (x : Bits I) (S : Finset I) : 0 ≤ cyl m x S :=
  sum_nonneg (fun _ _ => by split;exact hm.pos _;exact le_rfl)

omit [Fintype B] in
theorem outputs (hm : Distribution m) (p : Bits I → A) : Distribution (output m p) where
  pos _ := sum_nonneg (fun _ _ => by split;exact hm.pos _;exact le_rfl)
  total := by unfold output; rw [sum_comm]; simp [hm.total]

omit [Fintype A] [Fintype B] in
theorem Determines.lower (h : Determines L p w) (hm : Distribution m)
    (hx : w x ≠ 0) (hf : Fits L (p x) x) :
    cyl m x (L.reads (p x)) ≤ output m p (p x) := by
  apply sum_le_sum
  intro y _
  split
  · next hy =>
    have hh := h _ hx y (fun i hi => (hy i hi).trans (hf i hi))
    simp [hh]
  · split; exact hm.pos _; exact le_rfl

omit [Fintype A] [Fintype B] in
theorem Slice.upper (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y) (hx : w x ≠ 0) :
    joint p s w (p x) (s x) ≤ cyl m x (L.reads (p x) ∪ R.reads (s x)) := by
  apply sum_le_sum
  intro y _
  split
  · next hy =>
    by_cases hz : w y = 0
    · rw [hz]; split; exact hm.pos _; exact le_rfl
    have hg := h.follow y hz
    rw [Paired,hy.1,hy.2] at hg
    have ha : Agrees x y (L.reads (p x) ∪ R.reads (s x)) := by
      intro i hi
      rcases mem_union.mp hi with hl|hr
      · exact (h.follow x hx).1.agrees hg.1 i hl
      · exact (h.follow x hx).2.agrees hg.2 i hr
    simp only [ha,ite_true]
    exact hw y
  · split; exact hm.pos _; exact le_rfl

def Ratio (m : Bits I → ℝ) (x : Bits I) (S T : Finset I) (C : ℝ) :=
  cyl m x (S ∪ T) ≤ C * (cyl m x S * cyl m x T)

theorem Slice.price (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (hc : 0 < C)
    (hr : ∀ x, w x ≠ 0 → Ratio m x (L.reads (p x)) (R.reads (s x)) C) :
    Costed p s w C := by
  refine ⟨hc,_,_,outputs hm p,outputs hm s,fun a b => ?_⟩
  by_cases hh : joint p s w a b = 0
  · rw [hh]
    exact mul_nonneg hc.le (mul_nonneg ((outputs hm p).pos _) ((outputs hm s).pos _))
  obtain ⟨x,rfl,rfl,hx⟩ := origin hh
  refine (h.upper hm hw hx).trans ((hr x hx).trans (mul_le_mul_of_nonneg_left ?_ hc.le))
  exact mul_le_mul (hp.lower hm hx (h.follow x hx).1) (hs.lower hm hx (h.follow x hx).2)
    (cyl_pos hm _ _) ((outputs hm p).pos _)

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
