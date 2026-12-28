import MettapediaFourColor.LocalPortThreeFivesSpare

/-!
# Growing a component from its root pays for every new vertex
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


attribute [local instance] Classical.propDecidable

def arcs (H : SimpleGraph W) (S : Finset W) :=
  (S ×ˢ S).filter fun e => H.Adj e.1 e.2

@[simp] theorem mem_arcs {S : Finset W} {v : W × W} :
    v ∈ arcs H S ↔ v.1 ∈ S ∧ v.2 ∈ S ∧ H.Adj v.1 v.2 := by
  simp [arcs,and_assoc]

private theorem more {T : Finset W} {x y : W} (hx : x ∈ T) (hy : y ∉ T)
    (edge : H.Adj x y) :
    (arcs H T).card + 2 ≤ (arcs H (insert y T)).card := by
  classical
  have sub : insert (x,y) (insert (y,x) (arcs H T)) ⊆ arcs H (insert y T) := by
    intro w h
    simp only [Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    · simp [hx,edge]
    · simp [hx,edge.symm]
    obtain ⟨u,v,t⟩ := mem_arcs.mp h
    simp [u,v,t]
  have first : (x,y) ∉ insert (y,x) (arcs H T) := by simp [edge.ne,hy]
  have next : (y,x) ∉ arcs H T := by simp [hy]
  simpa only [Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem next,
    Nat.add_assoc] using Finset.card_le_card sub

theorem connected_size {S : Finset W} {r : W} (m : r ∈ S) (L : SimpleGraph W)
    (sub : L ≤ H) (closed : ∀ ⦃x y⦄, x ∈ S → L.Adj x y → y ∈ S)
    (path : ∀ x ∈ S, L.Reachable r x) :
    2 * S.card ≤ (arcs H S).card + 2 := by
  classical
  let opts := S.powerset.filter fun T => r ∈ T ∧ 2 * T.card ≤ (arcs H T).card + 2
  have start : ({r} : Finset W) ∈ opts := by simp [opts,m]
  obtain ⟨T,mt,best⟩ := Finset.exists_max_image opts Finset.card ⟨_,start⟩
  obtain ⟨ts,rt,bill⟩ := Finset.mem_filter.mp mt
  have ts := Finset.mem_powerset.mp ts
  have inside {x y} (hx : x ∈ T) (e : L.Adj x y) : y ∈ T := by
    by_contra miss
    have cand : insert y T ∈ opts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (closed (ts hx) e) ts), Finset.mem_insert_of_mem rt,?_⟩
      have pay := more hx miss (sub e)
      rw [Finset.card_insert_of_notMem miss]
      omega
    have big := best _ cand
    rw [Finset.card_insert_of_notMem miss] at big
    omega
  have all : S ⊆ T := by
    intro x h
    have reach := path x h
    rw [reachable_iff_reflTransGen] at reach
    clear h
    induction reach with
    | refl => exact rt
    | tail _ adj ih => exact inside ih adj
  rwa [Finset.Subset.antisymm all ts]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
