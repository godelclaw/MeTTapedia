import Mettapedia.Combinatorics.WitnessRigidity.ServiceAdaptive

/-!
# A partition menu from any positive integer intersection matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceMatrix
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} [Fintype Z] {t : Z → Z → ℕ} {n : ℕ}

abbrev Item (t : Z → Z → ℕ) := Σ z : Z × Z, Fin (t z.1 z.2)

def test (t : Z → Z → ℕ) (x y : Item t) := y = x

def indexOf (c : Bool) (x : Item t) := if c then x.1.2 else x.1.1

def menu (t : Z → Z → ℕ) (c : Bool) (z : Z) := univ.filter (fun x : Item t => indexOf c x = z)

def margin (t : Z → Z → ℕ) (c : Bool) (z : Z) : ℚ :=
  if c then ∑ x, (t x z : ℚ) else ∑ y, (t z y : ℚ)

theorem success (c : Bool) (x : Item t) (z : Z) :
    successes (test t) (menu t c) x z ↔ indexOf c x = z := by
  rw [successes,alone_success (R := test t x) (d := x) (fun _ => Iff.rfl)]
  simp [menu]

theorem partitioned (t : Z → Z → ℕ) (c : Bool) :
    partitions (successes (test t) (menu t c)) := by
  intro x
  simp_rw [success]
  exact ⟨indexOf c x,rfl,fun _ h => h.symm⟩

theorem crossed (ht : ∀ i j, 0 < t i j) :
    Crossed (fun c => successes (test t) (menu t c)) := by
  intro a
  refine ⟨⟨(a false,a true),⟨0,ht _ _⟩⟩,fun c => (success _ _ _).mpr ?_⟩
  cases c <;> rfl

theorem loads (t : Z → Z → ℕ) (c : Bool) :
    loadAt (successes (test t) (menu t c)) = margin t c := by
  funext z
  rw [load_sum,Fintype.sum_sigma]
  simp only [success,indexOf,Fintype.sum_prod_type]
  cases c <;> simp [sum_ite_irrel,margin]

def valid (t : Z → Z → ℕ) (M : (Fin n → Z) → Fin n → Bool) :=
  Valid (joint n (test t)) (spliceList (menu t) M)

theorem valid_iff (ht : ∀ i j, 0 < t i j) (M : (Fin n → Z) → Fin n → Bool) :
    valid t M ↔ Separated M :=
  splice_valid (partitioned t) (crossed ht)

def deficit (t : Z → Z → ℕ) (M : (Fin n → Z) → Fin n → Bool) (k b : ℕ) :=
  Shortfall ask (offers (successes (joint n (test t)) (spliceList (menu t) M))) k b

theorem deficit_iff {M : (Fin n → Z) → Fin n → Bool} (h : Separated M) (k b : ℕ) :
    deficit t M k b ↔ excess (picked M (fun _ => margin t)) k ≤ b := by
  rw [deficit,splice_success,load_slots (adaptive_partitions (partitioned t) h.resolves),
    load_adaptive]
  simp only [loads]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceMatrix
