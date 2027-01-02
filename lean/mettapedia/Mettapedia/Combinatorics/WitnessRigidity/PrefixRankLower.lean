import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankCuts

/-!
# Prefix rank lower bounds

At each cut, the left and right matrix products meet at one state.
The coefficient matrix factors through the state space. Its minors
remain zero after specializing regular output entries, even if the
individual factors themselves admit no specialization.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {E K : Type*} {n m q w : ℕ}
section Ring
variable [CommRing K]

abbrev Layers (E K : Type*) (n w : ℕ) := Fin n → E → Matrix (Fin w) (Fin w) K

def run (M : Layers E K n w) (x : Word E n) : Matrix (Fin w) (Fin w) K :=
  (List.ofFn fun i => M i (x i)).prod

def Realizes (f : Word E n → K) (w : ℕ) : Prop :=
  ∃ (M : Layers E K n w) (i j : Fin w), ∀ x, f x = run M x i j

theorem run_append (M : Layers E K (m+q) w) (a : Word E m) (b : Word E q) :
    run M (Fin.append a b) =
    run (fun i => M (Fin.castAdd q i)) a * run (fun i => M (Fin.natAdd m i)) b := by
  unfold run
  rw [List.ofFn_add, List.prod_append]
  congr 1
  · have eq (i : Fin m) : Fin.castLE (Nat.le_add_right m q) i = Fin.castAdd q i := rfl
    simp only [eq, Fin.append_left]
  · simp only [Fin.append_right]

end Ring

variable [Field K] [Fintype E] {f : Word E n → K}

theorem split_le {f : Word E (m+q) → K} (h : Realizes f w) :
    (split (m := m) (q := q) f).rank ≤ w := by
  obtain ⟨M,i,j,hM⟩ := h
  let L : Matrix (Word E m) (Fin w) K :=
    Matrix.of fun a r => run (fun p => M (Fin.castAdd q p)) a i r
  let R : Matrix (Fin w) (Word E q) K :=
    Matrix.of fun r b => run (fun p => M (Fin.natAdd m p)) b r j
  have eq : split (m := m) (q := q) f = L * R := by
    ext a b
    simp [split,hM,run_append,L,R,Matrix.mul_apply]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _ |>.trans_eq (Fintype.card_fin _))

theorem Realizes.bounded [Nonempty E] (h : Realizes f w) : Bounded f w := by
  apply (bounded_iff f).mpr
  intro m q e
  subst n
  exact split_le h

/-- Only the complete word values must be regular at the chosen point. -/
def Limit (R L : Type*) [CommRing R] [Field L] (i : R →+* L) (v : R →+* K)
    (f : Word E n → K) (w : ℕ) : Prop :=
  ∃ c : Word E n → R, (∀ x, v (c x) = f x) ∧ Realizes (i ∘ c) w

theorem Limit.bounded [Nonempty E] {R L : Type*} [CommRing R] [Field L]
    {i : R →+* L} {v : R →+* K} (inj : Function.Injective i) (h : Limit R L i v f w) :
    Bounded f w := by
  obtain ⟨c,eq,r⟩ := h
  intro m hm
  have id : cut f m = (cut c m).map v := by
    ext x y
    exact (eq _).symm
  rw [id]
  exact (specialize _ i inj v).trans (r.bounded m hm)

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
