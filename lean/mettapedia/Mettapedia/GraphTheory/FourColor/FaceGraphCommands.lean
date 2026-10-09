import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mettapedia.GraphTheory.FourColor.StoppedRowColourTransport

/-! # Face recolouring histories induce physical shared edge commands

The three faces at every retained cubic vertex form an actual clique in
the face graph. A proper partial face transposition therefore acts uniformly
on that triangle. Its Klein-group edge differences undergo one fixed
transposition of the three nonzero edge colours. The output is one field on
the original edges, so the command retains the joint choices at both ends.
The interpretation is uniform; occurrence and suitable face-graph geometry
are supplied separately.
-/

namespace Mettapedia.GraphTheory.FourColor.FaceGraphCommands

open CubicRotationByteCertificate RotationPatchCommands StoppedRowColourTransport
open GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section
variable {F : Type*} [DecidableEq F] {G : SimpleGraph F}

/-- Every transposition of distinct face colours has one common derivative
on all edge differences. This is a four-element algebra check. -/
theorem transposition_derivative (a b : Color) (hab : a ≠ b) :
    ∃ pair : TaitColorPair, ∀ x y : Color,
      Equiv.swap a b x + Equiv.swap a b y =
        Color.swap pair.colors.1 pair.colors.2 (x + y) := by
  revert a b
  decide +kernel

omit [DecidableEq F] in
/-- Properness forces a partial transposition to be uniform on a clique. -/
theorem clique_choice (C D : G.Coloring Color) (a b : Color)
    (xs : Fin 3 → F) (clique : ∀ i j, i ≠ j → G.Adj (xs i) (xs j))
    (hpair : ∀ x, D x = C x ∨ D x = Equiv.swap a b (C x)) :
    ∃ selected : Bool, ∀ i,
      D (xs i) = if selected then Equiv.swap a b (C (xs i)) else C (xs i) := by
  classical
  by_cases same : ∀ i, D (xs i) = C (xs i)
  · exact ⟨false, same⟩
  · push Not at same
    obtain ⟨i, hi⟩ := same
    refine ⟨true, ?_⟩
    intro j
    by_cases hij : j = i
    · subst j
      exact (hpair (xs i)).resolve_left hi
    · by_cases active : C (xs j) = a ∨ C (xs j) = b
      · exact (hpair (xs j)).resolve_left
          (SimpleGraph.Coloring.changed_neighbour_of_pointwise_swap C D a b
            hpair hi (clique i j (fun h => hij h.symm)) active)
      · have fixed : Equiv.swap a b (C (xs j)) = C (xs j) :=
          Equiv.swap_apply_of_ne_of_ne (not_or.mp active).1 (not_or.mp active).2
        rcases hpair (xs j) with h | h
        · exact h.trans fixed.symm
        · exact h

variable {n m : Nat} [NeZero n] [NeZero m]
    (code : Code n m) (valid : code.Valid) (keep : Fin n → Prop)
    (faces : Fin n → Fin 3 → F)
    (field : G.Coloring Color → Fin m → Color)
    (clique : ∀ v, keep v → ∀ i j, i ≠ j → G.Adj (faces v i) (faces v j))
    (differences : ∀ C v, keep v → ∀ i : Fin 3,
      field C (code.edge (v, i)) = C (faces v i) + C (faces v (i + 1)))

include clique differences

/-- One proper partial face transposition gives a single physical command
on every retained original star, sharing one resulting edge field. -/
theorem partial_admitted (C D : G.Coloring Color) (a b : Color)
    (hpair : ∀ x, D x = C x ∨ D x = Equiv.swap a b (C x)) :
    ∃ pair flags, Admitted (code.rotation valid) keep (field C) (field D) pair flags := by
  classical
  by_cases hab : a = b
  · subst b
    have same : D = C := DFunLike.ext _ _ (fun x => by simpa using hpair x)
    subst D
    exact ⟨.redBlue, fun _ => false, fun _ _ => rfl⟩
  · obtain ⟨pair, derivative⟩ := transposition_derivative a b hab
    have choice (v : Fin n) (hv : keep v) : ∃ selected : Bool, ∀ i,
        D (faces v i) = if selected then Equiv.swap a b (C (faces v i))
          else C (faces v i) :=
      clique_choice C D a b (faces v) (clique v hv) hpair
    let flags (v : Fin n) : Bool := if hv : keep v then (choice v hv).choose else false
    refine ⟨pair, flags, ?_⟩
    rintro ⟨v, i⟩ hv
    change field D (code.edge (v, i)) =
      if flags v then Color.swap pair.colors.1 pair.colors.2 (field C (code.edge (v, i)))
      else field C (code.edge (v, i))
    rw [differences D v hv i, differences C v hv i]
    have h0 := (choice v hv).choose_spec i
    have h1 := (choice v hv).choose_spec (i + 1)
    have hf : flags v = (choice v hv).choose := dite_eq_left hv
    rw [hf]
    cases selected : (choice v hv).choose with
    | false => simpa only [selected, Bool.false_eq_true, ite_false] using congrArg₂ (· + ·) h0 h1
    | true =>
      have h0' : D (faces v i) = Equiv.swap a b (C (faces v i)) := by simpa [selected] using h0
      have h1' : D (faces v (i+1)) = Equiv.swap a b (C (faces v (i+1))) := by simpa [selected] using h1
      change D (faces v i) + D (faces v (i+1)) =
        Color.swap pair.colors.1 pair.colors.2 (C (faces v i) + C (faces v (i+1)))
      rw [h0', h1']
      exact derivative (C (faces v i)) (C (faces v (i+1)))

/-- Transport a complete finite history; consecutive stages retain the same
actual intermediate field. No bound on the history length is assumed. -/
theorem history_reach (C D : G.Coloring Color) (history : D ∈ G.KempeClosure C) :
    Reach (code.rotation valid) keep (field C) (field D) := by
  induction history with
  | refl => exact .refl
  | @tail D E history step ih =>
    obtain ⟨a, b, K, rfl⟩ := step
    have hpair : ∀ x, D.swapOnKempeComponent a b K x = D x ∨
        D.swapOnKempeComponent a b K x = Equiv.swap a b (D x) := by
      intro x
      by_cases hx : x ∈ D.kempeComponentSet a b K
      · exact Or.inr (D.swapOnKempeComponent_apply_of_mem hx)
      · exact Or.inl (D.swapOnKempeComponent_apply_of_not_mem hx)
    obtain ⟨pair, flags, admitted⟩ := partial_admitted code valid keep faces field clique differences
      D (D.swapOnKempeComponent a b K) a b hpair
    exact ih.tail ⟨pair, flags, admitted⟩

end
end Mettapedia.GraphTheory.FourColor.FaceGraphCommands
