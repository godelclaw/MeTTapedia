import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphGrid

/-!
# Exact equivalence between a local witness and all comparison pullbacks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

abbrev Code (s : List A) := Colour ⊕ A ⊕ (Fin (s.length-1) × Fin 3)

def finiteCode (s : List A) : Vert s ≃ Code s where
  toFun
    | ⟨.fixed a,_⟩ => .inl a
    | ⟨.input i,_⟩ => .inr (.inl i)
    | ⟨.inner j r,h⟩ => .inr (.inr (⟨j,h⟩,r))
  invFun
    | .inl a => ⟨.fixed a,trivial⟩
    | .inr (.inl i) => ⟨.input i,trivial⟩
    | .inr (.inr (j,r)) => ⟨.inner j r,j.isLt⟩
  left_inv := by rintro ⟨(_|_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_|⟨_,_⟩) <;> rfl

instance vertices [Fintype A] (s : List A) : Fintype (Vert s) :=
  Fintype.ofEquiv _ (finiteCode s).symm

theorem size [Fintype A] (s : List A) :
    Fintype.card (Vert s) = 3 + (Fintype.card A + (s.length-1)*3) := by
  rw [Fintype.card_congr (finiteCode s)]
  simp [Code,Colour,Fintype.card_sum,Fintype.card_prod]

def solution (s : List A) (C : Table A) :=
  (∀ x, agrees x (fun u => C u x)) ∧
  ∀ x, positive x → proper (closed s) (fun u => C u x)

def testable (o : A → Bool) (s : List A) :=
  ∃ C, solution s C ∧ preserves (indicators (board o s C))

variable [Fintype A] [Nonempty A] {o : A → Bool} {s : List A}

theorem exact : testable o s ↔ works o s := by
  constructor
  · rintro ⟨C,⟨e,g⟩,h⟩
    have r := (retains e).mp h.passes
    let T : Table A := fun u => if used s u then C u else fun _ => 2
    have ok (u) (p : used s u) : T u = C u := by simp [T,p]
    have base : ∀ x, agrees x (fun u => T u x) := by
      intro x
      exact ⟨fun c => by simp only; rw [ok (.fixed c) trivial]; exact (e x).1 c,
        fun i => by simp only; rw [ok (.input i) trivial]; exact (e x).2 i⟩
    apply (table_iff).mpr
    refine ⟨T,⟨base,?_⟩,?_⟩
    · intro u
      by_cases t : used s u
      · rw [ok _ t]
        exact r u t
      simp [T,t]
      exact ⟨true,fun _ _ _ => rfl⟩
    intro x p u v a
    simp only
    rw [ok _ a.used_both.1,ok _ a.used_both.2]
    exact g x p u v a
  intro w
  obtain ⟨C,c,g⟩ := realize w
  exact ⟨C,⟨c.colours,g⟩,three.mpr ((retains c.colours).mpr (fun v _ => c.owner v))⟩

theorem probes_iff :
    (∃ C, solution s C ∧ passes (indicators (board o s C))) ↔
      detectable o s := by
  simp only [← three,pulse_iff,← exact,testable]

theorem universal_test (k : 4 ≤ Fintype.card A) :
    (∀ o, testable o s) ↔ pivot s := by
  simp only [exact]
  exact characterization k

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
