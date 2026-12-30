import MettapediaFourColor.LocalPortSwirlTable
import MettapediaFourColor.LocalPortSwirlGuard

/-!
# Confinement to the twenty fields even when turns can be undone
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

def tick (t : Time) := Fin.ofNat 4 t.val
def raw (t : Time) := before (tick t) ∘ (shift^[t.val / 4])
def InOrbit (p : Pt → Ink) := ∃ t, p = raw t

theorem jump (t : Time) : raw (t+4) = raw t ∘ shift := by
  funext x
  fin_cases t <;> first | rfl | exact congrArg (before _) (period x).symm

theorem seed (i : Fin 4) : InOrbit (before i) :=
  ⟨Fin.ofNat 20 i.val,by fin_cases i <;> rfl⟩

theorem InOrbit.next (e : InOrbit p) : InOrbit (p ∘ shift) := by
  obtain ⟨t,rfl⟩ := e
  exact ⟨_,(jump t).symm⟩

theorem InOrbit.prev (e : InOrbit p) : InOrbit (p ∘ shift.symm) := by
  obtain ⟨t,rfl⟩ := e
  refine ⟨t-4,?_⟩
  have j := jump (t-4)
  rw [sub_add_cancel] at j
  rw [j,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem full_step (i : Fin 4) :
    InOrbit (after i) ∧ InOrbit (prior i) ∧ Spin.Full Rim (after i) ∧ Spin.Full Rim (prior i) := by
  have inv (x : Pt) : Rim (shift.symm x) ↔ Rim x := by
    simpa only [Equiv.apply_symm_apply] using (rim_shift (shift.symm x)).symm
  unfold after prior
  exact ⟨by split <;> [exact (seed 0).next; exact seed _],
    by split <;> [exact (seed 3).prev; exact seed _],
    by split <;> [exact Spin.full_pull _ rim_shift (complete 0); exact complete _],
    by split <;> [exact Spin.full_pull _ inv (complete 3); exact complete _]⟩

def Stays (p : Pt → Ink) :=
  Spin.Full Rim p ∧ ∀ ⦃H : SimpleGraph Pt⦄, Bounds H →
    Vertex.Proper H p ∧ (∀ ⦃q⦄, Solitary H Rim p q → InOrbit q) ∧
      ∀ ⦃q⦄, Vertex.Step H p q → Spin.Full Rim q

theorem stays (i : Fin 4) : Stays (before i) := by
  obtain ⟨a,b,c,d⟩ := full_step i
  refine ⟨complete i,fun H h => ⟨proper h i,?_,?_⟩⟩
  · intro j e
    rcases (protected_rim h i).only (single h i) (return_step h i) e with rfl|rfl
    · exact a
    · exact b
  · exact fun _ e => Spin.Guard.last (protected_rim h i) (single h i) (return_step h i)
      (complete i) c d e

theorem move_back (p : Pt → Ink) : (p ∘ shift.symm) ∘ shift = p := by
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem Stays.shifted (s : Stays p) : Stays (p ∘ shift) := by
  refine ⟨Spin.full_pull _ rim_shift s.1,fun H h => ?_⟩
  obtain ⟨hp,u,w⟩ := s.2 h.backward
  have e : (p ∘ shift) ∘ shift.symm = p := by
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  refine ⟨?_,?_,?_⟩
  · intro x y a
    apply hp
    change H.Adj (shift.symm (shift x)) (shift.symm (shift y))
    simpa only [Equiv.symm_apply_apply] using a
  · intro q s
    have r (x : Pt) : Rim (shift.symm x) ↔ Rim x := by
      simpa only [Equiv.apply_symm_apply] using (rim_shift (shift.symm x)).symm
    have m := Spin.solitary_pull _ r s
    rw [e] at m
    exact move_back q ▸ (u m).next
  · intro q t
    have m := Spin.pulled shift.symm t
    rw [e] at m
    exact move_back q ▸ Spin.full_pull _ rim_shift (w m)

theorem InOrbit.stays (e : InOrbit p) : Stays p := by
  obtain ⟨t,rfl⟩ := e
  have all (n : ℕ) : Stays (before (tick t) ∘ (shift^[n])) := by
    induction n with
    | zero => exact Swirl.stays _
    | succ n ih => exact ih.shifted
  exact all _

theorem closed (h : Bounds H) (t : ReflTransGen (Solitary H Rim) (before 0) p) : InOrbit p := by
  induction t with
  | refl => exact seed _
  | tail _ e ih => exact (ih.stays.2 h).2.1 e

theorem last_blocked (h : Bounds H) (t : ReflTransGen (Solitary H Rim) (before 0) p)
    (e : Vertex.Step H p q) : Spin.Full Rim q :=
  ((closed h t).stays.2 h).2.2 e

end
end FourColor.Augment.Local.Port.Vertex.Swirl
