import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverCircuit

/-!
# Changing observation order, reuse and advice

Every history from no marked bits to all of them that reveals at most
one new mark at a time has a balanced point. A different history can be
chosen for each model, even with hindsight. The resource here is the
number of distinct pairs of a mask and a fixed replacement word.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset

open Sum

variable {I S : Type*}

theorem passes (w : ℕ → ℕ) {n k : ℕ} (start : w 0 = 0)
    (last : k ≤ w n) (step : ∀ j < n, w (j+1) ≤ w j + 1) :
    ∃ j ≤ n, w j = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    by_cases h : k ≤ w n
    · obtain ⟨j, l, e⟩ := ih h fun i hi => step i (by omega)
      exact ⟨j, by omega, e⟩
    · have h' := step n (by omega)
      exact ⟨n+1, le_rfl, by omega⟩

namespace Network
variable {R B : Type*} [Fintype R] [DecidableEq R] {G : Network R B} {m : ℕ}

/-- A history may forget positions or see the same position again. -/
structure History (R B : Type*) [Fintype R] where
  cut : ℕ → Bits (R ⊕ B)
  stop : ℕ
  start : chosen (cut 0) = ∅
  finish : chosen (cut stop) = univ
  step : ∀ j < stop, (chosen (cut (j+1))).card ≤ (chosen (cut j)).card + 1

theorem History.balances (h : History R B) (size : Fintype.card R = 6*m) :
    ∃ j ≤ h.stop, Balanced (h.cut j) m := by
  obtain ⟨j, hj, eq⟩ := passes (fun i => (chosen (h.cut i)).card)
    (k := 3*m) (n := h.stop) (by simp [h.start]) (by simp [h.finish, size]; omega) h.step
  refine ⟨j, hj, ?_⟩
  simp only [Balanced, card_compl, size, eq]
  omega

/-- Only one retained word from a balanced point on the selected history
needs to work. A stronger promise of working at every point implies this
one. The labelled words may be shared across histories. -/
theorem hindsight (connected : G.Connects m) (size : Fintype.card R = 6*m)
    (parts : Finset S) (mask a : S → Bits (R ⊕ B))
    (ok : ∀ b, Models G.formula b → ∃ h : History R B,
      ∀ j ≤ h.stop, Balanced (h.cut j) m →
        ∃ s ∈ parts, mask s = h.cut j ∧ Models G.formula (splice (mask s) (a s) b)) :
    3^m ≤ parts.card * 2^m := by
  classical
  let chosenParts := parts.filter fun s => Balanced (mask s) m
  have bal : ∀ s ∈ chosenParts, Balanced (mask s) m := fun _ h => (mem_filter.mp h).2
  apply le_trans _ (Nat.mul_le_mul_right (2^m) (show chosenParts.card ≤ parts.card from
    card_le_card (filter_subset _ _)))
  apply stored connected chosenParts mask a bal
  intro b sat
  obtain ⟨h, serve⟩ := ok b sat
  obtain ⟨j, hj, hit⟩ := h.balances size
  obtain ⟨s, hs, e, works⟩ := serve j hj hit
  exact ⟨s, mem_filter.mpr ⟨hs, by rwa [e]⟩, works⟩

/-- The state and a bounded message together determine the cut and
replacement. The encoder can see the full input, with no restriction
on evaluation order or on its local computation. -/
theorem advice [Fintype S] (connected : G.Connects m) (bits : ℕ)
    (mask a : S × (Fin bits → Bool) → Bits (R ⊕ B))
    (choose : Bits (R ⊕ B) → S × (Fin bits → Bool))
    (ok : ∀ b, Models G.formula b →
      Balanced (mask (choose b)) m ∧ Models G.formula (splice (mask (choose b)) (a (choose b)) b)) :
    3^m ≤ Fintype.card S * 2^bits * 2^m := by
  classical
  let parts := univ.filter fun s => Balanced (mask s) m
  have b : parts.card ≤ Fintype.card S * 2^bits := by
    simpa using card_le_univ parts
  refine (stored connected parts mask a (fun _ h => (mem_filter.mp h).2) ?_).trans
    (Nat.mul_le_mul_right _ b)
  intro x hx
  exact ⟨choose x, mem_filter.mpr ⟨mem_univ _, (ok x hx).1⟩, (ok x hx).2⟩

end Network

/-- Blank the entire selected part. The remaining observation is just
the continuation, even on inputs with different selected assignments. -/
def suffixView (mask x : I → Bool) := splice mask (fun _ => false) x

theorem suffix_iff (mask x y : I → Bool) :
    suffixView mask x = suffixView mask y ↔ ∀ i, mask i = false → x i = y i := by
  constructor
  · intro eq i e
    simpa [suffixView, splice, e] using congrFun eq i
  · intro agree
    funext i
    cases e : mask i with
    | true => simp [suffixView, splice, e]
    | false => simp [suffixView, splice, e, agree i e]

/-- One state suffices if the output can be an arbitrary function of
the remaining coordinates. This existence statement gives no bound on
the description or the evaluation cost of that function. -/
theorem dependent_word (F : (I → Bool) → Prop) (mask : I → Bool) :
    ∃ out : Unit → (I → Bool) → I → Bool,
      ∀ x, F x → F (splice mask (out () (suffixView mask x)) x) := by
  classical
  have e (a x : I → Bool) : splice mask a (suffixView mask x) = splice mask a x := by
    funext i
    cases h : mask i <;> simp [splice, suffixView, h]
  let out (y : I → Bool) :=
    if h : ∃ a, F (splice mask a y) then h.choose else (fun _ => false)
  refine ⟨fun _ => out, fun x ok => ?_⟩
  have h : ∃ a, F (splice mask a (suffixView mask x)) := by
    have same : splice mask x x = x := by funext i; simp [splice]
    exact ⟨x, by rwa [e, same]⟩
  change F (splice mask (out (suffixView mask x)) x)
  rw [← e]
  simpa only [out, dite_eq_left h] using h.choose_spec

/-- Without disjointness the original verifier is just a conjunction
of local tests, one per clause. No dependence on the number of models. -/
theorem local_checks {J : Type*} (F : J → Clause I) :
    ∃ p : J → (I → Bool) → Prop,
      (∀ j, ∃ s : Finset I, s.card ≤ 3 ∧ Reads s (p j)) ∧
      ∀ x, Models F x ↔ ∀ j, p j x := by
  classical
  refine ⟨fun j x => Holds x (F j), fun j => ?_, fun _ => Iff.rfl⟩
  let s := univ.image fun i => (F j i).1
  refine ⟨s, card_image_le.trans_eq (by simp), ?_⟩
  rintro x y agree ⟨i, hi⟩
  exact ⟨i, (agree _ (mem_image_of_mem _ (mem_univ i))).symm.trans hi⟩
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
