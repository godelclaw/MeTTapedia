import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountGates

/-!
# Binary gate costs of padding and adjacent order checks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S T : Pool X} {f g h : X → Bool}

variable {v w : X → W}

def Access (S : Pool X) (v : X → W) (l : List (W → Bool)) :=
  ∀ f ∈ l, f ∘ v ∈ S

theorem comparator {l : List (W → Bool)} (hv : Access S v l) (hw : Access S w l) :
    Size S (fun x => decide (value l (v x) < value l (w x))) (6*l.length) := by
  induction l with
  | nil => simpa [value] using Size.const S false
  | cons p l ih =>
    have h₁ := (Size.raw (hv p List.mem_cons_self)).inv
    have h₂ := Size.raw (hw p List.mem_cons_self)
    have h₃ := ih (fun f hf => hv _ (List.mem_cons_of_mem _ hf))
      (fun f hf => hw _ (List.mem_cons_of_mem _ hf))
    simp only [value_lt_cons,List.length_cons]
    exact ((h₁.conj h₂).disj ((h₁.disj h₂).conj h₃)).more (by omega)

theorem zero_bits {l : List (W → Bool)} (hv : Access S v l) :
    Size S (fun x => decide (∀ f ∈ l, f (v x) = false)) (2*l.length) := by
  induction l with
  | nil => simpa using Size.const S true
  | cons p l ih =>
    have h₁ := (Size.raw (hv p List.mem_cons_self)).inv
    have h₂ := ih (fun f hf => hv _ (List.mem_cons_of_mem _ hf))
    have he : (fun x => decide (∀ f ∈ p::l, f (v x) = false)) =
        fun x => (!(p (v x))) && decide (∀ f ∈ l, f (v x) = false) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp
    rw [he,List.length_cons]
    exact (h₁.conj h₂).more (by omega)

variable [Fintype W]

attribute [-instance] Fintype.decidableForallFintype in
theorem blank (C : Bank W) (hv : Access S v C.read) :
    Size S (fun x => decide (v x = C.default)) (2*C.width) := by
  have he : (fun x => decide (v x = C.default)) =
      (fun x => decide (∀ f ∈ C.read, f (v x) = false)) := by
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro h p hp
      rw [h,C.read_default p hp]
    exact fun h => C.sep (fun p hp => (h p hp).trans (C.read_default p hp).symm)
  rw [he]
  exact zero_bits hv

theorem admits (C : Bank W) {z : X → Bool × W} (M : X → Finset W)
    (hf : (fun x => (z x).1) ∈ S) (hv : Access S (Prod.snd ∘ z) C.read)
    (hV : Size S (fun x => decide ((z x).2 ∈ M x)) n) :
    Size S (fun x => decide (admissible C.default (M x) (z x))) (n + 2*C.width + 4) := by
  have he : (fun x => decide (admissible C.default (M x) (z x))) =
      fun x => ((z x).1 && decide ((z x).2 ∈ M x)) ||
        (!(z x).1 && decide ((z x).2 = C.default)) := by
    funext x
    cases h : (z x).1 <;> simp [admissible,h]
  rw [he]
  have h := Size.raw hf
  exact ((h.conj hV).disj (h.inv.conj (blank C hv))).more (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
