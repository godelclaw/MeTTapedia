import MettapediaFourColor.LocalPortOddTrace

/-!
# Move the defect along a common boundary of the odd components

In a fixed trace a component is odd if and only if it contains
one of the two ends. When the ends belong to distinct components,
the two orders across their common boundary are the only choices
for another mark.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

theorem near_count (t : Near F i₀ j₀) (w : V) :
    Even (Finset.univ.filter (F.Reachable w)).card ↔
      (F.Reachable w i₀ ↔ F.Reachable w j₀) := by
  have b := t w
  have split (p : Prop) [Decidable p] (x : Ink) :
      (if p then unitBit + x else 0) =
        (if p then unitBit else 0) + (if p then x else 0) := by split <;> simp
  simp only [Pi.add_apply,split,Finset.sum_add_distrib,ink_zero] at b
  rw [Phase.Region.count_bit,← Finset.sum_const,Finset.sum_filter]
  change (∑ i, if F.Reachable w i then unitBit else 0) = 0 ↔ _
  rw [b]
  have eq := Phase.sees (a := unitBit) F w i₀ j₀
  have same : (∑ i, if F.Reachable w i then Phase.ends unitBit i₀ j₀ i else 0) =
      (if F.Reachable w i₀ ↔ F.Reachable w j₀ then (0 : Ink) else unitBit) := by
    refine Eq.trans ?_ (eq.trans ?_)
    · apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
    split_ifs <;> rfl
  rw [same]
  by_cases e : F.Reachable w i₀ ↔ F.Reachable w j₀ <;> simp [e,unitBit]

theorem closed (t : Near F i₀ j₀) :
    EvenParts F ↔ F.Reachable i₀ j₀ := by
  constructor
  · intro h
    exact ((near_count t _).mp (h i₀)).mp (.refl _)
  exact fun e w => (near_count t w).mpr ⟨(·.trans e),(·.trans e.symm)⟩

section
omit [DecidableEq V]

theorem shift_iff (t : Near F i₀ j₀) :
    Near F u₀ v₀ ↔ Phase.Pairing F i₀ j₀ u₀ v₀ := by
  rw [← Phase.two_iff (a := unitBit) (by decide +kernel)]
  constructor
  · intro h
    have e := Phase.join t h
    rwa [add_comm (fun _ => unitBit) (Phase.ends unitBit i₀ j₀),cancel_ends] at e
  intro h
  have e := Phase.join t h
  rwa [cancel_ends] at e

theorem boundary_iff (t : Near F i₀ j₀) (sep : ¬ F.Reachable i₀ j₀) :
    Near F u₀ v₀ ↔ (F.Reachable i₀ u₀ ∧ F.Reachable j₀ v₀) ∨
      (F.Reachable i₀ v₀ ∧ F.Reachable j₀ u₀) := by
  rw [shift_iff t,Phase.Pairing]
  simp [sep]

end

include g in
theorem allow (t : Near (traceEdges D A) i₀ j₀) {B : Face D → Prop}
    (add : ∀ i, A i → B i) : Near (traceEdges D B) i₀ j₀ := by
  obtain ⟨_,b,w⟩ := Phase.route g (sub D A) t
  exact Phase.balance g b fun _ _ n => w fun e => n (grown add e)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
