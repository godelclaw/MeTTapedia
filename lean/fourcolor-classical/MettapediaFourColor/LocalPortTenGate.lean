import MettapediaFourColor.LocalPortTenUniform
import MettapediaFourColor.LocalPortFiveArc
import MettapediaFourColor.LocalPortSixMove

/-!
# Opening a second site to move one vacancy

A blocked transfer from a six forces a chain even on the graph
with both sites missing. With just the source open every ordinary
hexagon pattern occurs. The two Kempe classes have different edges.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s : Finset W} {x y : W} {p q : W → Ink} {z : Fin 6 → W} [DecidableEq W]

def Transfer (G : SimpleGraph W) (t : Finset W) (p : W → Ink) (x y : W) :=
  ∃ q, Vertex.Route (erase G (· ∈ insert y t)) p q ∧
    Vertex.Proper (erase G (· ∈ (insert y t).erase x)) q

variable [G.LocallyFinite]

omit [G.LocallyFinite] in
theorem covers_tail (f : RimAt R x z) (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (stop : ¬ Transfer G t p x (z 0)) :
    Vertex.Covers (erase G (· ∈ insert (z 0) t)) p (z ∘ Fin.succ) := by
  intro r step c
  by_contra miss
  have mx : x ∈ insert (z 0) t := Finset.mem_insert_of_mem m
  have proper := Vertex.route_proper (reopen (Finset.subset_insert (z 0) t) ok) step
  refine stop ⟨_,step.trans (isolated mx r c),fill_free proper c ?_⟩
  intro j outside edge eq
  obtain ⟨i,rfl⟩ := f.covers edge
  cases i using Fin.cases with
  | zero => exact outside (Finset.mem_insert_self _ _)
  | succ k => exact miss ⟨k,eq⟩

theorem across (d : Triple.Atlas R) (f : RimAt R x z) (m : x ∈ t)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) (stop : ¬ Transfer G t p x (z 0)) :
    let E := erase G (· ∈ insert (z 0) t)
    (Vertex.forced E p).Adj (z 1) (z 5) ∧
    ∀ q, Vertex.Route E p q →
      (Vertex.chains E q (q (z 1) + q (z 5))).Reachable (z 1) (z 5) := by
  have e : (Vertex.forced (erase G (· ∈ insert (z 0) t)) p).Adj (z 1) (z 5) :=
    ends (six_disk d f (Finset.mem_insert_of_mem m)) tail_arc (covers_tail f m ok stop)
  exact ⟨e,fun _ w => Vertex.forced_chain e w rfl⟩

variable [Finite W]

theorem vacant_rim (d : Triple.Atlas R) (f : RimAt R x z) (m : x ∈ t)
    (six : G.degree x = 6) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (out : z 0 ∉ t) (stop : ¬ Transfer G t p x (z 0)) :
    ∀ i, z i ∉ t := by
  intro i mi
  obtain ⟨r,l,c,only⟩ := beside_hole d six (f.spoke 0) (f.spoke i)
    (fun e => out (e.symm ▸ mi)) m p mi
  have mx : x ∈ insert (z 0) t := Finset.mem_insert_of_mem m
  have sub := Finset.subset_insert (z 0) t
  refine stop ⟨_,(reopen_route sub ok l).trans (isolated mx r c),
    fill_free (reopen sub (Vertex.route_proper ok l)) c ?_⟩
  intro j h e v
  exact h (Finset.mem_insert.mpr (.inl (only (fun j => h (Finset.mem_insert_of_mem j)) e v)))

theorem ten_at (d : Triple.Atlas R) (f : RimAt R x z) (m : x ∈ t)
    (six : G.degree x = 6) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (out : z 0 ∉ t) (stop : ¬ Transfer G t p x (z 0)) (i : Fin 13) (hi : i < 10) :
    ∃ r, Vertex.Route (erase G (· ∈ t)) p r ∧ Hex.tag (r ∘ z) = i := by
  let := Fintype.ofFinite W
  let E := erase G (· ∈ t)
  let S := slice E (Vertex.Route E p)
  have ext := vacant_rim d f m six ok out stop
  have cl : Closed E S := (Stable.orbit E p).closed
  have proper (q) (mq : q ∈ S) : Proper (q ∘ z) := fun j =>
    cl.good q mq ⟨ext _,ext _,f.edge d.geo.triangular j⟩
  have tail (q) (mq : q ∈ S) :
      Function.Surjective (q ∘ z ∘ (Fin.succ : Fin 5 → Fin 6)) :=
    covers_tail f m ok stop q
      (reopen_route (Finset.subset_insert (z 0) t) ok (Finset.mem_filter.mp mq).2.2)
  have all (q) (mq : q ∈ S) : Full (q ∘ z) := by
    intro c
    obtain ⟨j,h⟩ := tail q mq c
    exact ⟨j.succ,h⟩
  have miss (q) (mq : q ∈ S) : uniqueAt (q ∘ z) 0 = 0 := by
    obtain ⟨j,h⟩ := tail q mq (q (z 0))
    exact ite_eq_right (fun k => j.succ_ne_zero (k _ h))
  have card := Hex.uniform (six_disk d f m) cl proper all miss i
  rw [ite_eq_left hi] at card
  have pos : 0 < S.card := Finset.card_pos.mpr
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,.refl⟩⟩
  rw [← card] at pos
  obtain ⟨r,mr⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp mr
  exact ⟨r,(Finset.mem_filter.mp a).2.2,b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
