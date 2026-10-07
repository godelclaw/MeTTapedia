import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mettapedia.GraphTheory.Kempe.Chain

/-!
# Reading a partial transposition from connected colour chains

Two proper colourings related by a partial transposition make the same
choice at every vertex of a connected active chain. Its root therefore
determines every colour on that chain. The statement is local to the
chain; transformations of other colour pairs outside it are permitted.
-/

namespace SimpleGraph.Coloring

variable {V α : Type*} {G : SimpleGraph V} [DecidableEq α]

theorem changed_of_active_adj (C D : G.Coloring α) (a b : α)
    {u v : V} (hua : C u = a ∨ C u = b)
    (hpair : D u = C u ∨ D u = Equiv.swap a b (C u))
    (hu : D u ≠ C u) (edge : G.Adj u v)
    (hva : C v = a ∨ C v = b) : D v ≠ C v := by
  have swapped := hpair.resolve_left hu
  have apart := C.valid edge
  have exchanged : Equiv.swap a b (C u) = C v := by
    rcases hua with hua | hua <;> rcases hva with hva | hva <;> simp_all
  intro same
  exact D.valid edge (swapped.trans (exchanged.trans same.symm))

/-- Properness forces a common identity-or-swap decision along a chain. -/
theorem read_on_active_chain (C D : G.Coloring α) (a b : α)
    (chain : List V) (connected : chain.IsChain G.Adj)
    (active : ∀ v ∈ chain, C v = a ∨ C v = b)
    (hpartial : ∀ v ∈ chain, D v = C v ∨ D v = Equiv.swap a b (C v))
    {root v : V} (hr : root ∈ chain) (hv : v ∈ chain) :
    D v = if D root = C root then C v else Equiv.swap a b (C v) := by
  classical
  have decisions : chain.IsChain (fun u v => D u ≠ C u ↔ D v ≠ C v) :=
    connected.imp_of_mem_imp fun u v hu hv edge =>
      ⟨fun changed => changed_of_active_adj C D a b (active u hu)
          (hpartial u hu) changed edge (active v hv),
       fun changed => changed_of_active_adj C D a b (active v hv)
          (hpartial v hv) changed edge.symm (active u hu)⟩
  have same : D root ≠ C root ↔ D v ≠ C v := by
    cases chain with
    | nil => simp at hr
    | cons head rest =>
        have fromHead (x : V) (hx : x ∈ head :: rest) :
            D head ≠ C head ↔ D x ≠ C x := by
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact decisions.rel_cons hx
        exact (fromHead root hr).symm.trans (fromHead v hv)
  by_cases fixed : D root = C root
  · rw [ite_eq_left fixed]
    by_contra changed
    exact (same.mpr changed) fixed
  · rw [ite_eq_right fixed]
    exact (hpartial v hv).resolve_left (same.mp fixed)

end SimpleGraph.Coloring
