import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportIntegral
import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportPrecision

/-!
# Interpreting bipartite flow boundaries as pairs of probability laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
def src (e : X × Y) : X ⊕ Y := .inl e.1
def dst (e : X × Y) : X ⊕ Y := .inr e.2
def left : X ⊕ Y → Prop := Sum.elim (fun _ => True) (fun _ => False)

def pair (p : X → ℝ) (q : Y → ℝ) : X ⊕ Y → ℝ := Sum.elim p (-q)
def fst (w : X ⊕ Y → ℝ) (x : X) := w (.inl x)
def snd (w : X ⊕ Y → ℝ) (y : Y) := - w (.inr y)

omit [Fintype X] [Fintype Y] in
theorem recover_pair (w : X ⊕ Y → ℝ) : pair (fst w) (snd w) = w := by
  funext z
  cases z <;> simp [pair,fst,snd]

omit [Fintype X] [Fintype Y] in
theorem across : Across (src (X := X) (Y := Y)) dst left :=
  ⟨fun _ => trivial,fun _ => id⟩

theorem row (x : X) (π : X × Y → ℝ) :
    net src dst π (Sum.inl x) = ∑ y, π (x,y) := by
  simp [net,Fintype.sum_prod_type,Finset.sum_apply,unitAt,src,dst,mul_ite]
  rw [sum_comm]
  simp

theorem col (y : Y) (π : X × Y → ℝ) :
    net src dst π (Sum.inr y) = -∑ x, π (x,y) := by
  simp [net,Fintype.sum_prod_type,Finset.sum_apply,unitAt,src,dst,mul_ite,sum_neg_distrib]

theorem net_joint {π : X × Y → ℝ} (hj : Joint p q π) : net src dst π = pair p q := by
  funext z
  cases z with
  | inl x => exact (row x π).trans (hj.row x)
  | inr y => rw [col,hj.col]; rfl

theorem mass_pair (p : X → ℝ) (q : Y → ℝ) : onLeft left (pair p q) = ∑ x, p x := by
  simp [onLeft,pair,left,Fintype.sum_sum_type]

def Plans (u : I × X × Y → ℝ) (w : X ⊕ Y → ℝ) := Family src dst left u w

omit [Fintype I] in
theorem plans (hp : Law p) (h : ∀ i, Joint p q (slice u i)) : Plans u (pair p q) :=
  ⟨fun z => (h z.1).nn z.2,(mass_pair p q).trans hp.total,fun i => net_joint (h i)⟩

omit [Fintype I] in
theorem Plans.joint (h : Plans u w) (i : I) : Joint (fst w) (snd w) (slice u i) := by
  refine ⟨fun e => h.nn (i,e),?_,?_⟩
  · intro x
    rw [← row,h.flow]
    rfl
  intro y
  have he := col y (slice u i)
  rw [h.flow] at he
  simp [snd,he]

omit [Fintype I] in
theorem Plans.laws [Nonempty I] (h : Plans u w) : Law (fst w) ∧ Law (snd w) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hj := h.joint i
  have hp : Law (fst w) := by
    refine ⟨fun x => ?_,?_⟩
    · rw [← hj.row]
      exact sum_nonneg fun _ _ => hj.nn _
    rw [← mass_pair (fst w) (snd w),recover_pair,h.total]
  refine ⟨hp,fun y => ?_,?_⟩
  · rw [← hj.col]
    exact sum_nonneg fun _ _ => hj.nn _
  have hh := (hj.law hp).total
  rw [Fintype.sum_prod_type,sum_comm] at hh
  simpa only [hj.col] using hh

omit [Fintype X] in
theorem grid.counts {m : ℕ} (h : grid m p) (hp : ∀ i, 0 ≤ p i) :
    LayerTransport.Counts m p := by
  intro i
  obtain ⟨z,hz⟩ := h i
  have hn : (0:ℝ) ≤ z := hz ▸ mul_nonneg (Nat.cast_nonneg _) (hp i)
  have he : 0 ≤ z := by exact_mod_cast hn
  refine ⟨z.toNat,?_⟩
  rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg he]

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
