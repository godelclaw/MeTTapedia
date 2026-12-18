import MettapediaFourColor.LocalLeast
import MettapediaFourColor.LocalPrice
import MettapediaFourColor.LocalSingular
import MettapediaFourColor.LocalContacts
import MettapediaFourColor.AugmentFrontier

/-! # The obstruction of least deficiency and then fewest compulsory edges -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}

theorem Least.front [DecidableRel G.Adj] (g : Geometry G)
    (a : Least G p) (pos : 0 < deficit G p)
    (s : State G M p) (k : rank M = deficit G p) :
    Frontier G M p := by
  have hit : ∃ i, Free M i := by
    obtain ⟨i,h⟩ := Finset.card_pos.mp (pos.trans_eq k.symm)
    exact ⟨i,(Finset.mem_filter.mp h).2⟩
  rcases classify g s hit with f|⟨N,r,t,l⟩
  · exact f
  exact (l.not_ge (k.trans_le ((a.lower r (Local.good t)).trans (minimum t)))).elim

theorem even_deficit [DecidableRel G.Adj] (g : Geometry G)
    (a : Good G p) : ∃ n, deficit G p = 2 * n := by
  have h := best_legal a
  have eq := count (M := best G p) (G := G) ⟨h.sub,h.unique⟩
  have k := G.sum_degrees_eq_twice_card_edges
  have u : (∑ _ : V, 3 : ℕ) = 2 * G.edgeFinset.card := by
    refine Eq.trans ?_ k
    refine Finset.sum_congr rfl fun i _ => (g.incidentDegree i).symm.trans ?_
    apply congrArg Finset.card
    ext; simp
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at u
  unfold deficit
  exact ⟨rank (best G p) / 2,by omega⟩

/-- All maximum optional completions at these signs are on the frontier.
The core records the free sites, including their simultaneous constraints. -/
structure Narrow (G : SimpleGraph V) (p : V → F2) (D : Finset V) : Prop where
  core : Core G p D
  small : deficit G p = 2
  witness : Spare G
  front : ∀ M, State G M p → rank M = deficit G p → Frontier G M p

theorem narrow [DecidableRel G.Adj] (g : Geometry G)
    (nt : ¬TaitColorable G) (s : Spare G) :
    ∃ p D, Narrow G p D ∧ Least G p := by
  classical
  have keep := s
  obtain ⟨x,y,u,v,f,a,q,r,_,_,_,_,_,_,ne,t,free⟩ := s
  have b : deficit G r ≤ 2 := by
    refine (minimum t).trans ?_
    rw [rank,free,Finset.card_pair (show u ≠ v from fun e => ne (congrArg q e))]
  have h := good t
  obtain ⟨p,l⟩ := least_exists (G := G) ⟨r,h⟩
  obtain ⟨D,a⟩ := core_exists l.good
  have pos : 0 < deficit G p := by
    by_contra! h0
    apply nt
    apply terminal g.triples (best_legal l.good)
    intro i f
    exact h0.not_gt (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩)
  have e := (l.lower r h).trans b
  obtain ⟨n,k⟩ := even_deficit g l.good
  exact ⟨p,D,⟨a,by omega,keep,fun _ => l.front g pos⟩,l⟩

end
end FourColor.Augment.Local
