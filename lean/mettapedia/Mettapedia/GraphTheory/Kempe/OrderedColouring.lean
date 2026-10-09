import Mettapedia.GraphTheory.Kempe.OrderedElimination

/-! # Native colouring witnesses from an elimination order

The same geometric order used for Kempe connectivity constructs a proper
colouring by restoring vertices in reverse order. The finite choice at each
vertex avoids its already coloured neighbours; no stored colour word or
Four Colour theorem is required.
-/

namespace Mettapedia.GraphTheory.Kempe.OrderedElimination

open SimpleGraph

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

theorem colour_suffix
    (low : ∀ v : Fin n, (suffix G v.val).degree v < Fintype.card α)
    (remaining k : Nat) (sum : remaining + k = n) :
    Nonempty ((suffix G k).Coloring α) := by
  classical
  induction remaining generalizing k with
  | zero =>
      exact ⟨.mk (fun _ => Classical.choice inferInstance) (by
        intro u v edge
        have later := edge.2.1
        have bound := u.isLt
        omega)⟩
  | succ remaining ih =>
      obtain ⟨C⟩ := ih (k+1) (by omega)
      have hk : k < n := by omega
      let v : Fin n := ⟨k,hk⟩
      let used : Finset α := ((suffix G k).neighborFinset v).image C
      have count : used.card < Fintype.card α :=
        (Finset.card_image_le).trans_lt (low v)
      obtain ⟨a,ha⟩ : ∃ a : α, a ∉ used := by
        by_contra! every
        have all : used = Finset.univ := Finset.eq_univ_iff_forall.mpr every
        rw [all,Finset.card_univ] at count
        exact Nat.lt_irrefl _ count
      have absent (w : Fin n) (edge : (suffix G k).Adj v w) : a ≠ C w := by
        intro equal
        apply ha
        exact Finset.mem_image.mpr
          ⟨w,(suffix G k).mem_neighborFinset v w |>.mpr edge,equal.symm⟩
      refine ⟨.mk (fun w => if w = v then a else C w) ?_⟩
      intro u w edge
      by_cases hu : u = v <;> by_cases hw : w = v
      · exact (edge.1.ne (hu.trans hw.symm)).elim
      · simp only [hu,hw,ite_true,ite_false]
        exact absent w (hu ▸ edge)
      · simp only [hu,hw,ite_true,ite_false]
        exact (absent u (hw ▸ edge.symm)).symm
      · simp only [hu,hw,ite_false]
        have uk : u.val ≠ k := fun h => hu (Fin.ext h)
        have wk : w.val ≠ k := fun h => hw (Fin.ext h)
        have afterU := edge.2.1
        have afterW := edge.2.2
        exact C.valid ⟨edge.1,by omega,by omega⟩

theorem colourable_of_order
    (low : ∀ v : Fin n, (suffix G v.val).degree v < Fintype.card α) :
    Nonempty (G.Coloring α) := by
  have result := colour_suffix G low n 0 (by omega)
  simpa only [suffix_zero] using result

/-- A bounded forward-neighbour chart supplies a native proper witness. -/
theorem forward_colourable {arity : Nat} (upper : Fin n → Fin arity → Nat)
    (higher : ∀ v s, upper v s < n → v.val < upper v s)
    (small : arity < Fintype.card α) :
    Nonempty ((forwardGraph upper).Coloring α) :=
  colourable_of_order (forwardGraph upper)
    (fun v => (forward_degree upper higher v).trans_lt small)

end Mettapedia.GraphTheory.Kempe.OrderedElimination
