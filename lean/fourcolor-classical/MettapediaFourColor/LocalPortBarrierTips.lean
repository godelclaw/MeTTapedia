import MettapediaFourColor.LocalPortBarrierSpokes
import MettapediaFourColor.LocalPortBarrierLine

/-!
# Reading a matching at a contracted neighbourhood

Let E contain the rim and all six tips of its spokes. Contract E
except for one specified tip. The lifted crossing either pairs that
tip to the rim or uses one of the other five tips. This gives a
matching outside E, or one with exactly the two named tips included.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Bridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M N : SimpleGraph V} {A B C S W : Finset V}
  {x y i j k l : V}


def trim (M : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj i j := M.Adj i j ∧ i ∉ W ∧ j ∉ W
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem clear_edge (hx : x ∈ W) (hy : y ∈ W) (a : OutsidePair K M (W \ {x,y}))
    (e : M.Adj x y) : Bare K W := by
  refine ⟨trim M W,⟨⟨fun _ _ h => a.sub h.1,fun _ _ _ l r => a.unique l.1 r.1⟩,
    fun _ _ h => h.2.1,?_⟩⟩
  intro i hi
  obtain ⟨j,h⟩ := a.meet i (fun q => hi (Finset.mem_sdiff.mp q).1)
  refine ⟨j,h,hi,fun m => ?_⟩
  have pos : j ∈ ({x,y} : Finset V) :=
    Classical.byContradiction fun n => a.out h.symm (Finset.mem_sdiff.mpr ⟨m,n⟩)
  rcases Finset.mem_insert.mp pos with rfl|t
  · have eq := a.unique h.symm e
    exact hi (eq.symm ▸ hy)
  rw [Finset.mem_singleton] at t
  subst j
  exact hi (by rwa [a.unique h.symm e.symm])

variable {p u : Fin 6 ↪ V}

def halo (W : Finset V) (u : Fin 6 ↪ V) := rimSet u ∪ W

theorem tip_mem (W : Finset V) (u : Fin 6 ↪ V) (i : Fin 6) :
    u i ∈ halo W u := Finset.mem_union_left _ (on_rim u i)

theorem Spokes.cross (r : Spokes K W p u) (i : Fin 6)
    (a : ∃ t ∈ (halo W u).erase (u i), ∃ M,
      OutsidePair K M (((halo W u).erase (u i)).erase t)) :
    Bare K (halo W u) ∨ ∃ j, i ≠ j ∧ Allows K (halo W u) (u i) (u j) := by
  obtain ⟨t,h,M,m⟩ := a
  obtain ⟨ne,inside⟩ := Finset.mem_erase.mp h
  have eq : ((halo W u).erase (u i)).erase t = halo W u \ {u i,t} := by
    ext
    simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [eq] at m
  rcases Finset.mem_union.mp inside with v|v
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp v
    exact .inr ⟨j,fun e => ne (congrArg u e.symm),M,m⟩
  left
  obtain ⟨j,e⟩ := m.meet t (by simp)
  have out : j ∉ W := by
    intro w
    exact m.out e.symm (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ w,
      by simp [e.ne.symm,show j ≠ u i from fun f => r.away i (f ▸ w)]⟩)
  obtain ⟨k,_,f⟩ := r.all t v j out (m.sub e)
  have same : j = u i := by
    by_contra bad
    exact m.out e.symm (Finset.mem_sdiff.mpr ⟨f ▸ tip_mem W u k,by simp [bad,e.ne.symm]⟩)
  rw [same] at e
  exact clear_edge (tip_mem W u i) (Finset.mem_union_right _ v) m e.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
