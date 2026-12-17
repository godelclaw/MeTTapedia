import Mettapedia.Combinatorics.WitnessRigidity.TwinExtend

/-!
# Classification of the equality case for the graph bound
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Z] [Module F Z]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (X →ₗ[F] Z)]
  {D : Finset (X × Z)}

omit [Fintype X] in
theorem Barrier.line (h : Barrier D) (size : D.card ≤ 2 * Fintype.card Z)
    {p q : X × Z} (i : p ∈ D) (j : q ∈ D) : q.1 = p.1 ∨ q.1 = -p.1 := by
  by_contra! e
  obtain ⟨L,a,b⟩ := extend_two p q (h.active _ i) (h.active _ j) e.1 e.2
  have v : q ∈ sectionAt D L := mem_filter.mpr ⟨j,b⟩
  rw [h.only size L (p := p) (mem_filter.mpr ⟨i,a⟩),mem_insert,mem_singleton] at v
  exact e.elim (fun f g => v.elim (fun r => f (congrArg Prod.fst r))
    (fun r => g (congrArg Prod.fst r)))

omit [Fintype X] in
theorem Barrier.minimal (h : Barrier D) (size : D.card ≤ 2 * Fintype.card Z) :
    ∃ d : X, d ≠ 0 ∧ ∀ t : X × Z, t ∈ D ↔ t.1 = d ∨ t.1 = -d := by
  obtain ⟨d,v⟩ := h.hits 0
  have u : (d,(0 : X →ₗ[F] Z) d) ∈ D := v
  have t := h.active _ u
  refine ⟨d,t,fun q => ⟨h.line size u,?_⟩⟩
  obtain ⟨f,g⟩ := Projective.exists_dual_eq_one F t
  have m (z : Z) : (d,z) ∈ D := by
    obtain ⟨a,k⟩ := h.hits (f.smulRight z)
    have l : (a,f.smulRight z a) ∈ D := k
    rcases h.line size u l with r | r
    · change a = d at r
      simpa [r,g] using l
    · change a = -d at r
      simpa [r,g] using h.rev _ l
  obtain ⟨x,y⟩ := q
  rintro (r|r)
  · change x = d at r
    exact r.symm ▸ m y
  change x = -d at r
  simpa [r] using h.rev _ (m (-y))

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
