import MettapediaFourColor.LocalPortShoreParity

/-!
# Four returning edges reduce completion to one common crossing
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

/-- The vertex records exactly which unions of local components are odd. -/
def Carries (H : SimpleGraph V) (R : Finset V) (i : V) :=
  i ∈ R ∧ ∀ S, Sealed H R S → (S.card % 2 = 1 ↔ i ∈ S)

def Passage (H : SimpleGraph V) (R : Finset V) :=
  ∃ i j, H.Adj i j ∧ Carries H R i ∧ Carries H Rᶜ j

omit [DecidableRel G.Adj] in
theorem fewer (u : Sealed H R S) : ports H S ≤ ports H R := by
  apply Finset.card_le_card
  intro d h
  obtain ⟨i,j⟩ := mem_exits.mp h
  exact mem_exits.mpr ⟨u.1 i,fun k => j (u.2 d.adj i k)⟩

omit [DecidableRel G.Adj] in
theorem carries_of_one (k : Full H M) (one : ports M R = 1)
    (e : M.Adj x y) (l : x ∈ R) (r : y ∉ R) : Carries H R x := by
  refine ⟨l,fun S t => ?_⟩
  have v := restrict t k.sub
  have b := (fewer v).trans_eq one
  rw [parity k S]
  constructor
  · intro odd
    by_contra outside
    have z : ports M S = 0 := by
      apply (no_ports _ _).mpr
      intro i j ij hi
      by_cases hj : j ∈ R
      · exact v.2 ij hi hj
      obtain ⟨a,c,_,_,_,only⟩ := single M R one
      have eq := (only ij (v.1 hi) hj).1.trans (only e l r).1.symm
      exact (outside (eq ▸ hi)).elim
    omega
  intro i
  have ne : ports M S ≠ 0 := fun h => r (v.1 ((no_ports _ _).mp h e i))
  omega

theorem passage_of_full (g : Geometry G) (b : Full G B) (h : Full (G \ B) H)
    (odd : R.card % 2 = 1) (four : ports (G \ B) R ≤ 4) :
    Passage (G \ B) R := by
  obtain ⟨K,k,one⟩ := one_of_four g b h odd four
  obtain ⟨i,j,u,v,e,_⟩ := single K R one
  have other : ports K Rᶜ = 1 := by
    rw [ports,Dual.Moment.Phase.Region.Splice.Barrier.flip]; exact one
  exact ⟨i,j,k.sub e,carries_of_one k one e u v,
    carries_of_one k other e.symm (Finset.mem_compl.mpr v)
      (fun z => Finset.mem_compl.mp z u)⟩

open FourColor.Augment.Local.Route

omit [DecidableRel G.Adj] in
theorem Passage.even (h : Passage H R) : evenOn H (fun _ => 1) := by
  obtain ⟨i,j,e,l,r⟩ := h
  intro U closed
  have part (S : Finset V) : Sealed H S (S.filter U) := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    exact fun _ _ ij m u => Finset.mem_filter.mpr ⟨u,closed (Finset.mem_filter.mp m).2 ij⟩
  have a := l.2 _ (part R)
  have b := r.2 _ (part Rᶜ)
  rw [Finset.mem_filter,and_iff_right l.1] at a
  rw [Finset.mem_filter,and_iff_right r.1] at b
  have link : U i ↔ U j := ⟨fun v => closed v e,fun v => closed v e.symm⟩
  have count : (R.filter U).card + (Rᶜ.filter U).card = (Finset.univ.filter U).card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union,Finset.union_compl]
  have := a.trans (link.trans b.symm)
  have z : Even (Finset.univ.filter U).card := by rw [Nat.even_iff]; omega
  obtain ⟨m,eq⟩ := z
  rw [← Finset.sum_filter,Finset.sum_const,eq,add_smul,FourColor.Augment.Local.Route.twice]

theorem Passage.complete (h : Passage (G \ B) R) (g : Geometry G) (b : Full G B) :
    ∃ K, Full (G \ B) K := by
  obtain ⟨_,u⟩ := fill h.even
  obtain ⟨K,k,_⟩ := graph_of_odd (fun i => (degree_instance_independent i _ _).trans
    (b.two g i)) u
  exact ⟨K,k⟩

theorem passage_iff (g : Geometry G) (b : Full G B)
    (odd : R.card % 2 = 1) (four : ports (G \ B) R ≤ 4) :
    Passage (G \ B) R ↔ ∃ K, Full (G \ B) K :=
  ⟨fun u => u.complete g b,fun ⟨_,k⟩ => passage_of_full g b k odd four⟩

end Shore

end
end FourColor.Augment.Local.Port.Height
