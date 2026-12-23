import Mettapedia.GSLT.Dynamics.StrategicComposition
import Mathlib.Order.Lattice.Nat

/-!
# An exact potential for comparison of all path costs

Give the source an initial allowance. The greatest valid potential
at a reachable term is the least unused allowance over every path
reaching it. The statement covers arbitrarily many paths and terms.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Potential
open BudgetDisclosure

variable {S : GSLT} {s x y : S.Term} {f g : S.LabeledStep → ℕ} {k : ℕ}
    {v : S.Term → ℕ}

def reach (S : GSLT) (s x : S.Term) := Nonempty (ExecutionPath S s x)

theorem extend (r : reach S s x) (h : S.Step x y) : reach S s y := by
  obtain ⟨p⟩ := r
  exact ⟨p.append (.cons ⟨h⟩ (.refl y))⟩

def valid (s : S.Term) (f g : S.LabeledStep → ℕ) (k : ℕ) (v : S.Term → ℕ) :=
  v s ≤ k ∧ ∀ {x y}, reach S s x → ∀ e : S.Step x y,
    g ⟨_,_,e⟩ + v y ≤ v x + f ⟨_,_,e⟩

def bounded (s : S.Term) (f g : S.LabeledStep → ℕ) (k : ℕ) :=
  ∀ {x}, ∀ p : ExecutionPath S s x, spent g p ≤ k + spent f p

theorem along (ok : valid s f g k v) (r : reach S s x) (p : ExecutionPath S x y) :
    spent g p + v y ≤ v x + spent f p := by
  induction p with
  | refl => simp [spent]
  | cons step q ih =>
    have first := ok.2 r step.down
    have rest := ih (extend r step.down)
    simp only [spent,events_cons,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem whole (ok : valid s f g k v) (p : ExecutionPath S s y) :
    spent g p + v y ≤ k + spent f p :=
  (along ok ⟨.refl s⟩ p).trans (Nat.add_le_add_right ok.1 _)

theorem sound (ok : valid s f g k v) : bounded s f g k :=
  fun p => (Nat.le_add_right ..).trans (whole ok p)

def balances (s : S.Term) (f g : S.LabeledStep → ℕ) (k : ℕ) (x : S.Term) : Set ℕ :=
  {b | ∃ p : ExecutionPath S s x, k + spent f p - spent g p = b}

noncomputable def least (s : S.Term) (f g : S.LabeledStep → ℕ) (k : ℕ) (x : S.Term) :=
  sInf (balances s f g k x)

theorem at_most (f g : S.LabeledStep → ℕ) (k : ℕ) (p : ExecutionPath S s x) :
    least s f g k x ≤ k + spent f p - spent g p :=
  Nat.sInf_le (s := balances s f g k x) ⟨p,rfl⟩

theorem realizes (f g : S.LabeledStep → ℕ) (k : ℕ) (r : reach S s x) :
    ∃ p : ExecutionPath S s x, k + spent f p - spent g p = least s f g k x := by
  obtain ⟨q⟩ := r
  exact Nat.sInf_mem (s := balances s f g k x) ⟨_,q,rfl⟩

theorem greatest (ok : valid s f g k v) (r : reach S s x) :
    v x ≤ least s f g k x := by
  obtain ⟨p,e⟩ := realizes f g k r
  have := whole ok p
  omega

theorem complete (all : bounded s f g k) : valid s f g k (least s f g k) := by
  constructor
  · simpa [spent] using at_most f g k (.refl s)
  intro x y r step
  obtain ⟨p,e⟩ := realizes f g k r
  let q : ExecutionPath S x y := .cons ⟨step⟩ (.refl y)
  have pay := all (p.append q)
  have le := at_most f g k (p.append q)
  rw [spent_append,spent_append] at pay le
  have single (a : S.LabeledStep → ℕ) : spent a q = a ⟨x,y,step⟩ := by simp [spent,q]
  rw [single,single] at pay le
  omega

theorem iff_valid : bounded s f g k ↔ ∃ v, valid s f g k v :=
  ⟨fun h => ⟨_,complete h⟩,fun ⟨_,h⟩ => sound h⟩

end Potential
end Mettapedia.GSLT.Dynamics.StrategicObservation
