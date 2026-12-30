import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverDAG
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact

/-!
# Sharing residuals in a decomposable decision circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open DynamicCover (Rule DAG)
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {P : Machine I S} {e : S}

variable [Fintype I]

/-- A function gate, two literals and two conjunctions per state. -/
abbrev Gate (S : Set (Test I)) := S × Option (Bool × Bool)

def level (g : Gate S) :=
  match g.2 with
  | none => 2 * (scope g.1.val).card + 2
  | some (true,_) => 2 * (scope g.1.val).card + 1
  | some (false,_) => 0

def region (P : Machine I S) (g : Gate S) : Finset I :=
  match g.2 with
  | none => scope g.1.val
  | some (true,d) => here P g.1 ∪ scope (P.next g.1 d).val
  | some (false,_) => here P g.1

def positive (P : Machine I S) (g : Gate S) (x : Bits I) :=
  match g.2 with
  | none => g.1.val x
  | some (true,d) => (∃ i, P.query g.1 = some i ∧ x i = d) ∧ (P.next g.1 d).val x
  | some (false,d) => ∃ i, P.query g.1 = some i ∧ x i = d

theorem literal (P : Machine I S) (e : S) (d : Bool) :
    Rule (region P) (positive P) level 1 (e,some (false,d)) := by
  apply Rule.leaf
  · change (here P e).card ≤ 1
    unfold here
    split <;> simp
  intro x y he
  rintro ⟨i,hi,hx⟩
  exact ⟨i,hi,(he i (by simp [region,here,hi])).symm.trans hx⟩

theorem Reduced.pair (h : Reduced P) (e : S) (d : Bool) :
    Rule (region P) (positive P) level 1 (e,some (true,d)) := by
  cases hq : P.query e with
  | none =>
    apply Rule.choice
    rintro x ⟨⟨i,hi,_⟩,_⟩
    simp [hq] at hi
  | some i =>
    obtain ⟨he,hc⟩ := h.ask hq
    apply Rule.both (e,some (false,d)) (P.next e d,none)
    · simp [level]
    · have := shrink he d
      simp only [level,hc]
      omega
    · simp only [region,here,hq,hc,disjoint_singleton_left,in_scope]
      exact fixed _ _ _
    · exact fun _ => mem_union
    · exact fun _ => Iff.rfl

theorem Reduced.main (h : Reduced P) (e : S) :
    Rule (region P) (positive P) level 1 (e,none) := by
  cases hq : P.query e with
  | none =>
    exact .leaf (by simp [region,flat_scope (h.stop hq)]) (fun x y _ => h.stop hq x y)
  | some i =>
    obtain ⟨he,hc⟩ := h.ask hq
    apply Rule.choice
    intro x hx
    refine ⟨(e,some (true,x i)),by simp [level],?_,⟨⟨i,hq,rfl⟩,?_⟩,?_⟩
    · change here P e ∪ scope (P.next e (x i)).val ⊆ scope e.val
      rw [hc]
      exact union_subset (by simpa [here,hq] using in_scope.mpr he) (small ..)
    · change (P.next e (x i)).val x
      simpa [hc,fixBit] using (show e.val x from hx)
    · rintro z ⟨⟨j,hj,hz⟩,hw⟩
      obtain rfl := Option.some.inj (hq.symm.trans hj)
      change (P.next e (x i)).val z at hw
      change e.val z
      simpa [hc,fixBit,← hz] using hw

def Reduced.circuit (h : Reduced P) : DAG I (Gate S) 1 where
  level := level
  scope := region P
  yes := positive P
  rules := by
    rintro ⟨e,_|⟨_|_,d⟩⟩
    · exact h.main e
    · exact literal P e d
    · exact h.pair e d

theorem representation (hs : Closed S) (hf : f ∈ S) :
    ∃ (D : DAG I (Gate S) 1) (g : Gate S), D.yes g = f := by
  obtain ⟨P,hp,_⟩ := hs.program ⟨f,hf⟩
  exact ⟨hp.circuit,(⟨f,hf⟩,none),rfl⟩

theorem gate_count : Fintype.card (Gate S) = 5 * Fintype.card S := by
  simp [Gate,mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
