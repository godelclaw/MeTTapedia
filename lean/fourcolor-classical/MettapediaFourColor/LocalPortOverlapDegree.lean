import MettapediaFourColor.LocalPortOverlapRuns

/-!
# The two neighbours of a barred root lie off its boundary run

An odd path needs two different neighbours in the other part.
Together with the two rim neighbours these require four positions.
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


theorem four [Fintype W] (h : Bar H b x p)
    (l : H.Adj x i) (r : H.Adj x j) (d : i ≠ j)
    (one : b i = b x) (two : b j = b x) : 4 ≤ H.degree x := by
  obtain ⟨s,t,u,v,a,c,_,ne⟩ := h
  have si : s ≠ i := fun e => a ((congrArg b e).trans one)
  have sj : s ≠ j := fun e => a ((congrArg b e).trans two)
  have ti : t ≠ i := fun e => c ((congrArg b e).trans one)
  have tj : t ≠ j := fun e => c ((congrArg b e).trans two)
  have st : s ≠ t := fun e => ne (congrArg p e)
  have sub : ({s,t,i,j} : Finset W) ⊆ H.neighborFinset x := by
    intro w e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rw [mem_neighborFinset]
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have m := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree] at m
  simpa [st,si,sj,ti,tj,d] using m

theorem limits [Fintype W]
    (disk : PlanarCuts H z) (no : Stuck H z) (e : b ∘ z = runs) (hp : Lift H b p) :
    (Bar H b (z 0) p → 4 ≤ H.degree (z 0)) ∧
    (Bar H b (z 3) p → 4 ≤ H.degree (z 3)) := by
  have eq (i : Fin 6) : b (z i) = runs i := congrFun e i
  have inj := injective disk no hp.1
  constructor
  · intro l
    exact four l (disk.rim 0) (disk.rim 5).symm
      (inj.ne (by decide)) (by rw [eq,eq]; rfl) (by rw [eq,eq]; rfl)
  intro r
  exact four r (disk.rim 2).symm (disk.rim 3)
    (inj.ne (by decide)) (by rw [eq,eq]; rfl) (by rw [eq,eq]; rfl)

theorem low_roots [Fintype W]
    (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (i : H.degree (z 0) ≤ 3) (j : H.degree (z 3) ≤ 3) :
    ∃ q, Vertex.Proper H q ∧ Fill (q ∘ z) := by
  by_contra! no
  obtain ⟨q,h,e,_⟩ := arrive disk ok (fun _ path => no _ (Vertex.route_proper ok path)) false
  obtain ⟨hp,s⟩ := relabel (Vertex.route_proper ok h) e
  have t := limits disk no s hp
  exact (blocked disk no s hp).elim (fun k => (by have := t.1 k; omega))
    (fun k => (by have := t.2 k; omega))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
