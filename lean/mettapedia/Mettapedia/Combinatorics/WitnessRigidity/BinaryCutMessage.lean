import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutTree

/-!
# One message followed by an answer bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank
open scoped Classical

variable {X Y I K : Type*} [Field K] [Fintype I]

def Computes (R : X → Y → Prop) (d : ℕ) :=
  ∃ t : Tree X Y, t.value = R ∧ t.depth ≤ d

theorem send {n : ℕ} (f : Y → Fin n → Bool) (g : (Fin n → Bool) → X → Prop) :
    Computes (fun x y => g (f y) x) (n+1) := by
  induction n with
  | zero =>
    let z : Fin 0 → Bool := fun _ => false
    refine ⟨.ask (.inl (g z)) (.leaf True) (.leaf False),?_,le_rfl⟩
    funext x y
    have e : f y = z := Subsingleton.elim _ _
    by_cases h : g z x <;> simp [Tree.value,read,e,h]
  | succ n ih =>
    let tail := fun y => Fin.tail (f y)
    let step := fun (b : Bool) (v : Fin n → Bool) => g (Fin.cons b v)
    obtain ⟨t,a,b⟩ := ih tail (step true)
    obtain ⟨u,c,d⟩ := ih tail (step false)
    refine ⟨.ask (.inr (fun y => f y 0 = true)) t u,?_,Nat.succ_le_succ (max_le b d)⟩
    funext x y
    rw [Tree.value,a,c]
    have e : step (f y 0) (tail y) = g (f y) := congrArg g (Fin.cons_self_tail (f y))
    rw [← e]
    cases h : f y 0 <;> simp [read,h]

theorem message (f : Y → I) (g : I → X → Prop) :
    Computes (fun x y => g (f y) x) (Nat.clog 2 (Fintype.card I) + 1) := by
  let n := Nat.clog 2 (Fintype.card I)
  obtain ⟨e⟩ : Nonempty (I ↪ (Fin n → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact Nat.le_pow_clog (by decide) _)
  have h := send (e ∘ f) (Function.extend e g (fun _ _ => False))
  simpa only [Function.comp_apply,e.injective.extend_apply] using h

/-- Each column is either a given predicate or a constant false column. -/
def Describes (R : X → Y → Prop) (f : Y → Option I) (g : I → X → Prop) :=
  ∀ x y, R x y ↔ ∃ i, f y = some i ∧ g i x

theorem short {R : X → Y → Prop} {f : Y → Option I} {g : I → X → Prop}
    (h : Describes R f g) : Computes R (Nat.clog 2 (Fintype.card I+1)+1) := by
  let w := fun b : Option I => b.elim (fun _ => False) g
  have eq : R = fun x y => w (f y) x := by
    funext x y
    rw [propext (h x y)]
    cases e : f y <;> simp [w]
  rw [eq,← Fintype.card_option]
  exact message f w

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
