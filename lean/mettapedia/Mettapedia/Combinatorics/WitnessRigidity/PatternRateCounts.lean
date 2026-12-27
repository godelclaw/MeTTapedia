import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitPower

/-!
# The two extremal counts for a repeated witness interface
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

variable {W X P : Type*} {R : W → X → Prop} {r k n m : ℕ} [Fintype W]

noncomputable def ordered (R : W → X → Prop) : ℕ :=
  Nat.findGreatest (Triangular R univ) (Fintype.card W)

noncomputable def free (R : W → X → Prop) (n : ℕ) :=
  freeWidth (repeatTest R n) univ

noncomputable def priced (R : W → X → Prop) (n : ℕ) :=
  ordered (repeatTest R n)

theorem ordered_bound (h : Triangular R univ r) : r ≤ ordered R := by
  apply Nat.le_findGreatest _ h
  obtain ⟨w,_,p⟩ := h
  simpa using Fintype.card_le_of_injective w p.1

theorem ordered_pattern (R : W → X → Prop) : Triangular R univ (ordered R) := by
  refine Nat.findGreatest_spec (Nat.zero_le _) ?_
  exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem free_le [Preorder P] (p : W → X → P) :
    freeWidth R univ ≤ width R p univ := by
  obtain ⟨s,h,priv,eq⟩ := width_attained R (fun _ _ => (0 : ℕ)) univ
  refine le_trans (le_of_eq eq.symm) (card_le_width h ?_)
  intro w hw
  obtain ⟨x,hx,u⟩ := priv w hw
  exact ⟨x,hx,fun v hv ok _ => u v hv ok le_rfl⟩

theorem le_ordered [LinearOrder P] (p : W → P) :
    width R (fixed p) univ ≤ ordered R :=
  ordered_bound (triangular_of_le (p := p) le_rfl)

theorem free_le_priced (R : W → X → Prop) (n : ℕ) : free R n ≤ priced R n :=
  le_ordered (R := repeatTest R n) (fun _ => (0 : ℕ))

theorem priced_le (R : W → X → Prop) (n : ℕ) : priced R n ≤ Fintype.card W ^ n := by
  obtain ⟨w,_,p⟩ := ordered_pattern (repeatTest R n)
  simpa only [priced, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective w p.1

theorem free_pos {w : W} {x : X} (h : R w x) (n : ℕ) : 0 < free R n := by
  apply Nat.succ_le_iff.mp
  apply free_iff.mpr
  exact ⟨fun _ _ => w,fun _ _ => x,fun _ _ _ => Subsingleton.elim _ _,
    fun _ => mem_univ _, fun _ _ => h,fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem empty (h : ¬∃ w x, R w x) (hn : 0 < n) : priced R n = 0 := by
  by_contra ht
  obtain ⟨w,x,p⟩ := ordered_pattern (repeatTest R n)
  exact h ⟨_,_,p.2.2.1 ⟨0,Nat.pos_of_ne_zero ht⟩ ⟨0,hn⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
