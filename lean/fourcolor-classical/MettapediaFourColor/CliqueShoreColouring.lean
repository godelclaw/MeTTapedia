import MettapediaFourColor.CliqueSeparatorColouring

/-!
# Complete colouring witnesses on isomorphic clique shores

The two geometric carriers may have unrelated vertex types. Exact graph
isomorphisms transport their complete fields to the shores, and a single
palette aligns the shared clique. The full reconstruction retains both
fields, with one common palette on the second shore.
-/
namespace FourColor.CliqueShoreColouring

open SimpleGraph CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V A B C : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (GA : SimpleGraph A) (GB : SimpleGraph B)

def pull {s : Finset V} (iso : GA ≃g G.induce (s : Set V)) (colour : GA.Coloring C) :
    ColouringOn G s C :=
  SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

omit [Fintype V] [DecidableEq V] in
theorem pull_apply {s : Finset V} (iso : GA ≃g G.induce (s : Set V))
    (colour : GA.Coloring C) (v : A) : pull G GA iso colour (iso v) = colour v :=
  congrArg colour (iso.toEquiv.symm_apply_apply v)

omit [Fintype V] [DecidableEq V] in
theorem transport_apply (s t : Finset V) (same : s = t) (colour : ColouringOn G s C)
    (v : V) (first : v ∈ s) (second : v ∈ t) :
    (same ▸ colour) ⟨v,second⟩ = colour ⟨v,first⟩ := by
  subst t
  rfl

theorem reconstruct (s t u : Finset V) (split : Split G Finset.univ s t) (same : u = t)
    (leftIso : GA ≃g G.induce (s : Set V)) (rightIso : GB ≃g G.induce (u : Set V))
    (a : GA.Coloring C) (b : GB.Coloring C) :
    ∃ p : Equiv.Perm C, ∃ full : G.Coloring C,
      (∀ v, full (leftIso v).val = a v) ∧
      (∀ v, full (rightIso v).val = p (b v)) := by
  let left := pull G GA leftIso a
  let rawRight := pull G GB rightIso b
  let right : ColouringOn G t C := same ▸ rawRight
  obtain ⟨p,whole,leftExact,rightExact⟩ := CliqueSeparatorColouring.reconstruct G split left right
  let full : G.Coloring C := SimpleGraph.Coloring.mk
    (fun v => whole ⟨v,Finset.mem_univ _⟩) (fun edge => whole.valid edge)
  refine ⟨p,full,?_,?_⟩
  · intro v
    calc
      full (leftIso v).val = left (leftIso v) := leftExact _ (leftIso v).property
      _ = a v := pull_apply G GA leftIso a v
  · intro v
    have oldMember := (rightIso v).property
    have newMember : (rightIso v).val ∈ t := same ▸ oldMember
    have transport := transport_apply G u t same rawRight (rightIso v).val oldMember newMember
    calc
      full (rightIso v).val = p (right ⟨(rightIso v).val,newMember⟩) :=
        rightExact _ newMember
      _ = p (rawRight (rightIso v)) := congrArg p transport
      _ = p (b v) := congrArg p (pull_apply G GB rightIso b v)

end
end FourColor.CliqueShoreColouring
