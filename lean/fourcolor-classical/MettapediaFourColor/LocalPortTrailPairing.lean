import MettapediaFourColor.LocalPortTrailMask

/-!
# Pair all changes and keep exactly one copy of each required path pair
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {c : W → F2} {m : Fin k → F2}

structure Pairing (m : Fin k → F2) where
  mate : Fin k → Fin k
  inverse : Function.Involutive mate
  active : ∀ i, mate i ≠ i ↔ i ∈ jumps m

def Carries (P : Pairing m) (H : SimpleGraph W) (z : Fin k → W) (c : W → F2) :=
  ∀ i, i ∈ jumps m → Sides H z c i (P.mate i)

theorem pairing (disk : Divides H z) (cl : Closed H z c m) :
    ∃ P : Pairing m, Carries P H z c := by
  classical
  have choose (i : Fin k) : ∃ j, (i ∈ jumps m → j ∈ jumps m ∧ Sides H z c i j) ∧
      (i ∉ jumps m → j = i) := by
    by_cases h : i ∈ jumps m
    · obtain ⟨j,s,r⟩ := cl i h
      exact ⟨j,fun _ => ⟨s,r⟩,fun n => (n h).elim⟩
    exact ⟨i,fun n => (h n).elim,fun _ => rfl⟩
  choose f data using choose
  have inv : Function.Involutive f := by
    intro i
    by_cases h : i ∈ jumps m
    · obtain ⟨t,a⟩ := (data i).1 h
      exact ((data _).1 t).2.unique disk a.symm
    rw [(data i).2 h,(data i).2 h]
  have active (i) : f i ≠ i ↔ i ∈ jumps m :=
    ⟨fun ne => Classical.byContradiction fun e => ne ((data i).2 e),
      fun u => ((data i).1 u).2.apart.symm⟩
  exact ⟨⟨f,inv,active⟩,fun i h => ((data i).1 h).2⟩

theorem Carries.closed {P : Pairing m} (h : Carries P H z c) : Closed H z c m := by
  intro i s
  refine ⟨P.mate i,(P.active _).mp ?_,h i s⟩
  rw [P.inverse]
  exact ((P.active i).mpr s).symm

theorem Carries.unique (disk : Divides H z) {P Q : Pairing m}
    (p : Carries P H z c) (q : Carries Q H z c) : P.mate = Q.mate := by
  funext i
  by_cases h : i ∈ jumps m
  · exact (p i h).unique disk (q i h)
  have f (t : Pairing m) : t.mate i = i := Classical.byContradiction fun n => h ((t.active i).mp n)
  rw [f P,f Q]

theorem Carries.planar (disk : Divides H z) {P : Pairing m} (p : Carries P H z c)
    {i j} (x : i ∈ jumps m) (y : j ∈ jumps m) (d : j ≠ i) (e : j ≠ P.mate i) :
    between i (P.mate i) j ↔ between i (P.mate i) (P.mate j) :=
  (p i x).noncrossing disk (p j y) d e

def Pairing.leads (P : Pairing m) := (jumps m).filter fun i => i < P.mate i

theorem Pairing.size (P : Pairing m) : 2 * P.leads.card = (jumps m).card := by
  let back := (jumps m).filter fun i => ¬ i < P.mate i
  have eq : P.leads.card = back.card := by
    apply Finset.card_bij (fun i _ => P.mate i)
    · intro i h
      have a := (Finset.mem_filter.mp h).2
      apply Finset.mem_filter.mpr
      rw [← P.active,P.inverse]
      exact ⟨a.ne,not_lt.mpr a.le⟩
    · exact fun _ _ _ _ e => P.inverse.injective e
    intro i h
    obtain ⟨s,d⟩ := Finset.mem_filter.mp h
    have a := lt_of_le_of_ne (le_of_not_gt d) ((P.active i).mpr s)
    refine ⟨P.mate i,Finset.mem_filter.mpr ?_,P.inverse _⟩
    rw [← P.active,P.inverse]
    exact ⟨a.ne.symm,a⟩
  have split : P.leads.card + back.card = (jumps m).card :=
    Finset.card_filter_add_card_filter_not ..
  omega

end
end FourColor.Augment.Local.Port.Vertex.Trail
