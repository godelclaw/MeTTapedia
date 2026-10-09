import Mettapedia.GraphTheory.Kempe.LowDegreePalette

/-!
# Kempe connectivity from a low-degree elimination order

This assembles the low-degree lifting argument of Las Vergnas and Meyniel
(1981), also stated in Lemma 1.1 of Bonamy, Delecroix and Legrand-Duchesne,
*Kempe changes in degenerate graphs*, https://arxiv.org/abs/2112.02313.
Every two proper colourings are joined by a finite history of actual component
switches when each vertex has fewer later neighbours than palette colours.
The order is geometric input; no colouring table or runtime bound is assumed.
-/

namespace Mettapedia.GraphTheory.Kempe.OrderedElimination

open SimpleGraph

variable {n : Nat}

/-- Earlier vertices remain in the carrier as isolated vertices. -/
def suffix (G : SimpleGraph (Fin n)) (k : Nat) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ k ≤ u.val ∧ k ≤ v.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : Nat) :
    DecidableRel (suffix G k).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ k ≤ u.val ∧ k ≤ v.val))

@[simp] theorem suffix_zero (G : SimpleGraph (Fin n)) : suffix G 0 = G := by
  ext u v
  simp [suffix]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Restore the order one vertex at a time, lifting the same smaller history.
Only active suffix observations must agree; isolated earlier values are free. -/
theorem connect_suffix
    (low : ∀ v : Fin n, (suffix G v.val).degree v < Fintype.card α)
    (remaining k : Nat) (sum : remaining + k = n)
    (C D : (suffix G k).Coloring α) :
    ∃ final : (suffix G k).Coloring α,
      final ∈ (suffix G k).KempeClosure C ∧
      ∀ x : Fin n, k ≤ x.val → final x = D x := by
  classical
  induction remaining generalizing k with
  | zero =>
    refine ⟨C, .refl, ?_⟩
    intro x hx
    have := x.isLt
    omega
  | succ remaining ih =>
    have hk : k < n := by omega
    let v : Fin n := ⟨k, hk⟩
    let nextC : (suffix G (k+1)).Coloring α := .mk C (by
      intro x y h
      exact C.valid ⟨h.1, Nat.le_trans (Nat.le_succ k) h.2.1,
        Nat.le_trans (Nat.le_succ k) h.2.2⟩)
    let nextD : (suffix G (k+1)).Coloring α := .mk D (by
      intro x y h
      exact D.valid ⟨h.1, Nat.le_trans (Nat.le_succ k) h.2.1,
        Nat.le_trans (Nat.le_succ k) h.2.2⟩)
    obtain ⟨next, history, agrees⟩ := ih (k+1) (by omega) nextC nextD
    have away : ∀ x y : Fin n, x ≠ v → y ≠ v →
        (suffix G k).Adj x y → (suffix G (k+1)).Adj x y := by
      intro x y hx hy h
      have hxk : x.val ≠ k := fun he => hx (Fin.ext he)
      have hyk : y.val ≠ k := fun he => hy (Fin.ext he)
      have hxx := h.2.1
      have hyy := h.2.2
      exact ⟨h.1, by omega, by omega⟩
    obtain ⟨middle, reached, retained⟩ :=
      SimpleGraph.Coloring.kempeClosure_lifts_vertex_palette v
        (show (suffix G k).degree v < Fintype.card α from low v)
        away history C (fun _ _ => rfl)
    have later (x : Fin n) (hx : x ≠ v) (hkx : k ≤ x.val) :
        middle x = D x := by
      have hxk : x.val ≠ k := fun he => hx (Fin.ext he)
      exact (retained x hx).trans (agrees x (by omega))
    let final : (suffix G k).Coloring α :=
      .mk (fun x => if x = v then D v else middle x) (by
        intro x y h
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact (h.1.ne (hx.trans hy.symm)).elim
        · simp only [hx, hy, ite_true, ite_false]
          rw [later y hy h.2.2]
          exact D.valid (hx ▸ h)
        · simp only [hx, hy, ite_true, ite_false]
          rw [later x hx h.2.1]
          exact D.valid (hy ▸ h)
        · simpa only [hx, hy, ite_false] using middle.valid h)
    have final_apply (x : Fin n) :
        final x = (if x = v then D v else middle x) := rfl
    have last : final ∈ (suffix G k).KempeClosure middle := by
      apply middle.mem_kempeClosure_of_pointwise_swap final (middle v) (D v)
      intro x
      by_cases hx : x = v
      · right
        simp [final_apply, hx]
      · left
        simp [final_apply, hx]
    refine ⟨final, reached.trans last, ?_⟩
    intro x hx
    by_cases h : x = v
    · simp [final_apply, h]
    · simpa [final_apply, h] using later x h hx

/-- Every two proper colourings have a finite compatible component history. -/
theorem connected
    (low : ∀ v : Fin n, (suffix G v.val).degree v < Fintype.card α)
    (C D : G.Coloring α) : D ∈ G.KempeClosure C := by
  have result : ∀ C D : (suffix G 0).Coloring α,
      D ∈ (suffix G 0).KempeClosure C := by
    intro C D
    obtain ⟨final, reached, agrees⟩ := connect_suffix G low n 0 (by omega) C D
    have same : final = D := DFunLike.ext _ _ (fun x => agrees x (Nat.zero_le _))
    simpa only [same] using reached
  rw [suffix_zero] at result
  exact result C D

/-- At most `arity` later neighbours are stored at each ordered vertex.
Out-of-range entries are unused slots. -/
def forwardGraph {arity : Nat} (upper : Fin n → Fin arity → Nat) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ s, upper u s = v.val ∨ upper v s = u.val
  symm := ⟨by
    intro u v h
    obtain ⟨s, hs⟩ := h.2
    exact ⟨h.1.symm, s, hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {arity : Nat} (upper : Fin n → Fin arity → Nat) :
    DecidableRel (forwardGraph upper).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ s, upper u s = v.val ∨ upper v s = u.val))

/-- The chart supplies a degree bound, not a colouring or a repair strategy. -/
theorem forward_degree {arity : Nat} (upper : Fin n → Fin arity → Nat)
    (higher : ∀ v s, upper v s < n → v.val < upper v s) (v : Fin n) :
    (suffix (forwardGraph upper) v.val).degree v ≤ arity := by
  classical
  let choices : Fin arity → Fin n := fun s =>
    if h : upper v s < n then ⟨upper v s, h⟩ else v
  have sub : (suffix (forwardGraph upper) v.val).neighborFinset v ⊆
      Finset.univ.image choices := by
    intro x hx
    have h := (suffix (forwardGraph upper) v.val).mem_neighborFinset v x |>.mp hx
    obtain ⟨s, hs⟩ := h.1.2
    rcases hs with he | he
    · have lt : upper v s < n := he ▸ x.isLt
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _,
        Fin.ext (by simp [choices, he])⟩
    · have lt : upper x s < n := he ▸ v.isLt
      have forward := higher x s lt
      have later := h.2.2
      omega
  change ((suffix (forwardGraph upper) v.val).neighborFinset v).card ≤ arity
  calc
    _ ≤ (Finset.univ.image choices).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Fin arity)).card := Finset.card_image_le
    _ = arity := by simp

/-- A bounded forward-neighbour chart supports every proper colouring input. -/
theorem forward_connected {arity : Nat} (upper : Fin n → Fin arity → Nat)
    (higher : ∀ v s, upper v s < n → v.val < upper v s)
    (small : arity < Fintype.card α)
    (C D : (forwardGraph upper).Coloring α) :
    D ∈ (forwardGraph upper).KempeClosure C :=
  connected (forwardGraph upper)
    (fun v => (forward_degree upper higher v).trans_lt small) C D

end Mettapedia.GraphTheory.Kempe.OrderedElimination
