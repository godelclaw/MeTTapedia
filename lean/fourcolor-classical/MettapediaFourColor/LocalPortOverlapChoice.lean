import MettapediaFourColor.LocalPortOverlapSwitch

/-!
# One exchange at a trivalent corner

In a left obstruction at most one neighbour of the first root is
coloured 2 if the root has degree three. Its component must reverse
the side immediately. In all cases a blocked root costs at least
four neighbours in the exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


theorem unique [Fintype W] (disk : PlanarCuts H z) (no : Stuck H z)
    (hp : Vertex.Proper H p) (e : p ∘ z = meet) (small : H.degree (z 0) ≤ 3)
    (i j) (hi : H.Adj (z 0) i) (hj : H.Adj (z 0) j)
    (ci : p i = ink 2) (cj : p j = ink 2) : i = j := by
  by_contra ne
  have off (u) (c : p u = ink 2) : u ≠ z 1 ∧ u ≠ z 5 := by
    have d : ink 2 ≠ ink 3 := by decide +kernel
    exact ⟨fun h => d (c.symm.trans ((congrArg p h).trans (congrFun e 1))),
      fun h => d (c.symm.trans ((congrArg p h).trans (congrFun e 5)))⟩
  have sub : ({i,j,z 1,z 5} : Finset W) ⊆ H.neighborFinset (z 0) := by
    intro w t
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact disk.rim 0
    exact (disk.rim 5).symm
  have d15 : z 1 ≠ z 5 := (injective disk no hp).ne (by decide)
  have size := (Finset.card_le_card sub).trans
    ((card_neighborFinset_eq_degree _ _).le.trans small)
  simp [ne,(off _ ci).1,(off _ ci).2,(off _ cj).1,(off _ cj).2,d15] at size

theorem immediate [Fintype W] (disk : PlanarCuts H z) (no : Stuck H z)
    (hp : Vertex.Proper H p) (e : p ∘ z = meet) (left : Side H z false (low p))
    (small : H.degree (z 0) ≤ 3) :
    ∃ q, Turnover H z p q ∧ Vertex.Proper H q ∧ q ∘ z = meet ∧ Side H z true (low q) := by
  obtain ⟨l,s⟩ := relabel hp e
  have can := (move_iff l (x := z 0)).mpr fun t =>
    (show ¬ 4 ≤ H.degree (z 0) by omega) ((limits disk no s l).1 t)
  obtain ⟨x,u,pc⟩ := source hp e left
  let q := Vertex.flip H p (ink 3) x
  have act : Turnover H z p q := ⟨x,u,pc,misses disk no hp e can u pc,rfl⟩
  obtain ⟨hq,_,same,_⟩ := turnover_proper act hp
  have w := same.symm.trans e
  refine ⟨q,act,hq,w,(split disk.divides no ⟨q,hq,fun _ => rfl⟩ (alt_meet w)).resolve_left ?_⟩
  intro t
  obtain ⟨j,r,c⟩ := source hq w t
  have mem : j ∈ red H z q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,c⟩
  have d := (Finset.mem_filter.mp ((drop hp e can u pc).1 mem)).2.2
  have eq := unique disk no hp e small x j u r pc d
  subst j
  unfold q Vertex.flip at c
  rw [ite_eq_left Reachable.rfl,pc] at c
  exact (by decide +kernel : ink 2 + ink 3 ≠ ink 2) c

def TestSite (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) :=
  ∃ q, Vertex.Route H p q ∧ Vertex.Proper H q ∧ q ∘ z = meet ∧
    Side H z false (low q) ∧
    (Bar H (part q) (z 0) (rename ∘ q) ∨
      (Bar H (part q) (z 3) (rename ∘ q) ∧ Change H z q))

theorem test_site [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (hp : Vertex.Proper H p) : TestSite H z p := by
  obtain ⟨q,path,u,e,left⟩ := begin_left disk no hp
  refine ⟨q,path,u,e,left,?_⟩
  obtain ⟨l,s⟩ := relabel u e
  by_cases h : Bar H (part q) (z 0) (rename ∘ q)
  · exact .inl h
  exact .inr ⟨(blocked disk no s l).resolve_left h,transition disk no u e left ((move_iff l).mpr h)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
