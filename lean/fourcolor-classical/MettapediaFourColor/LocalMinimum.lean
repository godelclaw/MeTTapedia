import MettapediaFourColor.LocalCore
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

structure Least (G : SimpleGraph V) (p : V → F2) : Prop where
  good : Good G p
  lower : ∀ q, Good G q → deficit G p ≤ deficit G q
  tie : ∀ q, Good G q → deficit G q = deficit G p → size (req G p) ≤ size (req G q)

theorem least_exists (g : ∃ r, Good G r) : ∃ p, Least G p := by
  let A := Finset.univ.filter (Good G)
  obtain ⟨r,h⟩ := g
  obtain ⟨q,a,l⟩ := A.exists_min_image (deficit G)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let B := A.filter fun p => deficit G p = deficit G q
  obtain ⟨p,b,j⟩ := B.exists_min_image (fun p => size (req G p)) ⟨q,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨t,k⟩ := Finset.mem_filter.mp b
  exact ⟨p,(Finset.mem_filter.mp t).2,fun u y =>
    k.trans_le (l u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)),
    fun u y e => j u (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y⟩,e.trans k⟩)⟩

theorem Least.block (a : Least G p) (b : Good G q) :
    released G q p + loss G q p ≤ released G p q + loss G p q ∧
    (released G q p + loss G q p = released G p q + loss G p q →
      released G p q ≤ released G q p) := by
  have i := a.lower q b
  have j := accounting a.good b
  refine ⟨by omega,fun e => ?_⟩
  have l := a.tie q b (by omega)
  have := delta (req G p) (req G q)
  unfold released at *
  omega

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
    refine Finset.sum_congr rfl fun i _ => (g.cubic i).symm.trans ?_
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
    apply terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic) (best_legal l.good)
    intro i f
    exact h0.not_gt (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩)
  have e := (l.lower r h).trans b
  obtain ⟨n,k⟩ := even_deficit g l.good
  exact ⟨p,D,⟨a,by omega,keep,fun _ => l.front g pos⟩,l⟩

end
end FourColor.Augment.Local
