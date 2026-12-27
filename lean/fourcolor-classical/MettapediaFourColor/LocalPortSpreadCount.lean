import MettapediaFourColor.LocalPortSpreadPrice

/-!
# Count old marks missed by any perfect matching

Count with a plus on one sign and a minus on the other. The
two ends of an unmarked edge cancel. The calculation also applies
when pins occur on both sides.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Spread
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p q : V → F2} {m d e : G.Dart} {n i j : ℕ} {u v : Face D}
  {A : Face D → Prop}

def weight (p : V → F2) (a : F2) (i : V) : ℤ := if p i = a then 1 else -1

def meet (G H : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) :=
  (marked G (req G p)).filter fun t => H.Adj t.fst t.snd

theorem balance (p : V → F2) (a : F2) (H : SimpleGraph V) :
    ∑ d ∈ meet G H p, weight p a d.fst =
    ∑ d ∈ marked G H, weight p a d.fst := by
  let L := marked G (req G p)
  let B := marked G H
  have eq : meet G H p = B.filter (· ∈ L) := by
    ext d
    simp [meet,L,B,marked,and_comm]
  have zero : ∑ d ∈ B.filter (· ∉ L), weight p a d.fst = 0 := by
    apply Finset.sum_involution (fun d _ => d.symm)
    · intro d u
      have ne : p d.fst ≠ p d.snd := fun h => (Finset.mem_filter.mp u).2 ((ticks _).mpr h)
      have t := (show ∀ x y z : F2, x ≠ y → (x = z ↔ y ≠ z) by decide +kernel) _ _ a ne
      change weight p a d.fst + weight p a d.snd = _
      unfold weight
      split_ifs <;> first | decide | tauto
    · intro t _ _ eq
      exact t.adj.ne (congrArg (fun z : G.Dart => z.snd) eq)
    · intro t _; exact t.symm_symm
    intro t h
    obtain ⟨hit,out⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2.symm⟩,
        fun z => out ((ticks _).mpr ((ticks _).mp z).symm)⟩
  rw [eq,← Finset.sum_filter_add_sum_filter_not B (· ∈ L) (fun d => weight p a d.fst),
    zero,add_zero]

theorem regular (p : V → F2) (a : F2) (sub : M ≤ G)
    (degree : ∀ i, (M.neighborFinset i).card = n) :
    ∑ d ∈ meet G M p, weight p a d.fst = n * ∑ i, weight p a i := by
  rw [balance,← Finset.sum_fiberwise (marked G M) (fun d => d.fst)
    (fun d => weight p a d.fst),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let Y := (marked G M).filter fun d => d.fst = i
  have card : Y.card = n := by
    rw [← degree i]
    refine Finset.card_bij (fun t _ => t.snd) ?_ ?_ ?_
    · intro d h
      rw [mem_neighborFinset,← (Finset.mem_filter.mp h).2]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    · intro d h e k z
      exact Dart.ext _ _ (Prod.ext ((Finset.mem_filter.mp h).2.trans
        (Finset.mem_filter.mp k).2.symm) z)
    intro j h
    have e := (M.mem_neighborFinset i j).mp h
    exact ⟨⟨(i,j),sub e⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩,rfl⟩
  calc
    _ = ∑ _ ∈ Y, weight p a i :=
      Finset.sum_congr rfl fun _ h => congrArg (weight p a) (Finset.mem_filter.mp h).2
    _ = _ := by rw [Finset.sum_const,card,nsmul_eq_mul]

end Spread

end
end FourColor.Augment.Local.Port.Height
