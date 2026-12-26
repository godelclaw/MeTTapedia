import MettapediaFourColor.LocalPortSixSelection
import MettapediaFourColor.LocalPortSixStrands

/-!
# One exterior matching supports a whole rectangle

Follow the two paths starting at the two gaps. A path between
them finishes immediately. Otherwise either path or both can be
switched while keeping the third colour unchanged.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {V : Type} [Fintype V] [DecidableEq V] {G M N Q : SimpleGraph V}
  {w : Fin 6 ↪ V} {i j k l : Fin 6} {r : V → F2} {W : Finset V}

namespace Clean

variable {B : SimpleGraph V} {P : V → Prop}
open Moment.Phase.Region

variable [DecidableRel G.Adj]
variable (g : Geometry G) (side : ∀ t, G.Adj (w t) (w (t + 1)))
   (no : ¬TaitColorable G)

def ApartSix (a b : Fin 6) : Prop := a ≠ b ∧ a ≠ b + 1 ∧ a + 1 ≠ b

instance (a b : Fin 6) : Decidable (ApartSix a b) := by unfold ApartSix; infer_instance

include g side no

theorem Hosts.apart (h : Hosts G B w i j) (ne : i ≠ j) : ApartSix i j := by
  obtain ⟨_,m,_⟩ := h
  refine ⟨ne,?_,?_⟩
  · rintro rfl
    exact no (end_colour g side (.inr ⟨j,m.rev.toOutsidePair⟩) m.free m.clear)
  rintro rfl
  exact no (end_colour g side (.inr ⟨i,m.toOutsidePair⟩) m.free m.clear)

theorem Split.paths (s : Split G B M N w i j) (ne : i ≠ j) :
    ∃ k l, k ≠ i ∧ l ≠ j ∧
      (∀ a, (Bridge.diff M N).Reachable (w i) (w a) ↔ a = i ∨ a = k) ∧
      (∀ a, (Bridge.diff M N).Reachable (w j) (w a) ↔ a = j ∨ a = l) ∧
      ApartSix k j ∧ ApartSix i l ∧ ApartSix k l ∧
      Hosts G B w k j ∧ Hosts G B w i l ∧ Hosts G B w k l := by
  obtain ⟨k,ki,p⟩ := s.partner i
  obtain ⟨l,lj,q⟩ := s.partner j
  have P := Bridge.component M N (w i)
  have Q := Bridge.component M N (w j)
  have kj : k ≠ j := by
    rintro rfl
    have done : OutsidePair G (togglePath M N (w i)) ∅ := by
      refine s.switch P (Finset.empty_subset _) ?_
      intro t
      rw [p]
      simp
      tauto
    obtain ⟨avoid,free⟩ := s.retain P
    exact no (end_colour g side (.inl done) free (paired s.third avoid))
  have miss : ¬ (Bridge.diff M N).Reachable (w i) (w j) := by
    rw [p]
    exact not_or.mpr ⟨ne.symm,kj.symm⟩
  have il : i ≠ l := fun e => miss ((q i).mpr (.inr e)).symm
  have kl : k ≠ l := fun e => miss
    (((p k).mpr (.inr rfl)).trans ((q k).mpr (.inr e)).symm)
  have both : Bridge.Closed M N (fun x =>
      (Bridge.diff M N).Reachable (w i) x ∨ (Bridge.diff M N).Reachable (w j) x) :=
    fun _ _ e h => h.imp (P e) (Q e)
  have one : Hosts G B w k j := by
    refine s.offer P (fun t => ?_)
    rw [p]
    split <;> grind
  have two : Hosts G B w i l := by
    refine s.offer Q (fun t => ?_)
    rw [q]
    split <;> grind
  have last : Hosts G B w k l := by
    refine s.offer both (fun t => ?_)
    rw [p,q]
    split <;> grind
  exact ⟨k,l,ki,lj,p,q,one.apart g side no kj,two.apart g side no il,
    last.apart g side no kl,one,two,last⟩

theorem Split.bracket (s : Split G B M N w i (i + 2)) :
    (∀ a, (Bridge.diff M N).Reachable (w i) (w a) ↔ a = i ∨ a = i + 5) ∧
    (∀ a, (Bridge.diff M N).Reachable (w (i + 2)) (w a) ↔ a = i + 2 ∨ a = i + 3) ∧
    Hosts G B w (i + 5) (i + 2) ∧ Hosts G B w i (i + 3) ∧
    Hosts G B w (i + 5) (i + 3) := by
  obtain ⟨k,l,u,v,p,q,a,b,c,x,y,z⟩ :=
    s.paths g side no ((show ∀ x : Fin 6, x ≠ x + 2 by decide) i)
  obtain ⟨rfl,rfl⟩ := (show ∀ i k l : Fin 6, k ≠ i → l ≠ i + 2 →
    ApartSix k (i + 2) → ApartSix i l → ApartSix k l →
    i + 5 = k ∧ i + 3 = l by decide) i k l u v a b c
  exact ⟨p,q,x,y,z⟩

end Clean

end
end FourColor.Augment.Local.Port.Dual
