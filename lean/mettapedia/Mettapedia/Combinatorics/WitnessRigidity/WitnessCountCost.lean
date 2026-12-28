import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountPorts

/-!
# From arbitrary shared verifiers to bounded-size signed counters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable [Fintype W] {S : Pool X} {C : Bank W} {V : X × W → Bool} {T : Pool Y}

def Wires (T : Pool Y) (C : Bank W) (w : Y → Bool × W) :=
  (fun y => (w y).1) ∈ T ∧ Access T (Prod.snd ∘ w) C.read

theorem link_cost {a : Y → Bool × W} {z : Y → Row W n} (ha : Wires T C a)
    (hz : ∀ i, Wires T C (fun y => z y i)) :
    let _ := C.order
    Size T (fun y => decide (link (a y) (z y))) (6*C.width+3) := by
  let _ := C.order
  dsimp only
  cases n with
  | zero =>
    have he : (fun y => decide (link (a y) (z y))) = fun _ => true := by
      funext y
      rw [decide_eq_true_eq]
      trivial
    rw [he]
    exact (Size.const T _).more (Nat.zero_le _)
  | succ n =>
    have he : (fun y => decide (link (a y) (z y))) = fun y =>
        (!(z y 0).1 || ((a y).1 && decide (value C.read (a y).2 < value C.read (z y 0).2))) := by
      funext y
      rw [Bool.eq_iff_iff,decide_eq_true_eq,link,step]
      change ((z y 0).1 = true → (a y).1 = true ∧
        value C.read (a y).2 < value C.read (z y 0).2) ↔ _
      cases h : (z y 0).1 <;> simp
    rw [he]
    have h := (Size.raw (hz 0).1).inv.disj
      ((Size.raw ha.1).conj (comparator ha.2 (hz 0).2))
    exact h.more (by unfold Bank.width; omega)

theorem legal_cost (hv : Size (ports S C) V t) {x : Y → X} {z : Y → Row W n}
    (hx : ∀ f ∈ S, f ∘ x ∈ T) (hz : ∀ i, Wires T C (fun y => z y i)) :
    let _ := C.order
    Size T (fun y => decide (Legal C.default (accepts V (x y)) (z y)))
      (n*(t+8*C.width+9)) := by
  let _ := C.order
  dsimp only
  induction n with
  | zero =>
    have he : (fun y => decide (Legal C.default (accepts V (x y)) (z y))) = fun _ => true := by
      funext y
      rw [decide_eq_true_eq]
      trivial
    rw [he,Nat.zero_mul]
    exact Size.const T true
  | succ n ih =>
    let w (y) := rest (z y)
    have hw (i) : Wires T C (fun y => w y i) := hz i.succ
    have hh := admits C (z := fun y => z y 0) (fun y => accepts V (x y)) (hz 0).1
      (hz 0).2 (read_cost hv hx (hz 0).2)
    have h₁ := ih (z := w) hw
    have h₂ := link_cost (a := fun y => z y 0) (z := w) (hz 0) hw
    have he : (fun y => decide (Legal C.default (accepts V (x y)) (z y))) = fun y =>
        (decide (admissible C.default (accepts V (x y)) (z y 0)) &&
        (decide (Legal C.default (accepts V (x y)) (w y)) &&
        decide (link (z y 0) (w y)))) := by
      funext y
      rw [Bool.eq_iff_iff,decide_eq_true_eq,local_check]
      simp only [w,Bool.and_eq_true,decide_eq_true_eq]
    rw [he,Nat.succ_mul]
    exact (hh.conj (h₁.conj h₂)).more (by omega)

theorem negative_cost {z : Y → Row W n} (hz : ∀ i, Wires T C (fun y => z y i)) :
    Size T (fun y => negative (z y)) (4*n) := by
  induction n with
  | zero => exact Size.const T false
  | succ n ih =>
    have h := ih (z := fun y => rest (z y)) (fun i => hz i.succ)
    exact ((Size.raw (hz 0).1).xor h).more (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
