import Mettapedia.GraphTheory.FourColor.StoppedCapDuals
import Mettapedia.GraphTheory.FourColor.FaceGraphCommands
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential

/-! # One joint face carrier for the two actual exposed caps

The disjoint cap charts are retained in one ordered carrier. A complete
source-face correspondence gives one edge field throughout each history.
The bounded forward order connects arbitrary proper witnesses without a
colour-state catalogue.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapDualJoin

open StoppedCapDuals StoppedRowResidualGeometry CubicRotationByteCertificate
open Mettapedia.GraphTheory.Kempe.OrderedElimination
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open StoppedRowCommandConsumers.Residual228

def pack (s : Fin 2) (v : Fin 58) : Fin 116 := ⟨58*s.val + v.val, by omega⟩
def side (v : Fin 116) : Fin 2 := ⟨v.val / 58, by omega⟩
def localIndex (v : Fin 116) : Fin 58 := ⟨v.val % 58, Nat.mod_lt _ (by decide)⟩

@[simp] theorem side_pack (s : Fin 2) (v : Fin 58) : side (pack s v) = s := by
  apply Fin.ext
  change (58*s.val + v.val) / 58 = s.val
  omega

@[simp] theorem local_pack (s : Fin 2) (v : Fin 58) : localIndex (pack s v) = v := by
  apply Fin.ext
  change (58*s.val + v.val) % 58 = v.val
  omega

@[simp] theorem pack_split (v : Fin 116) : pack (side v) (localIndex v) = v := by
  apply Fin.ext
  change 58 * (v.val / 58) + v.val % 58 = v.val
  omega

theorem value_split (v : Fin 116) : v.val = 58*(side v).val + (localIndex v).val := by
  exact (congrArg Fin.val (pack_split v)).symm

def upper (v : Fin 116) (j : Fin 3) : Nat :=
  if StoppedCapDuals.upper (side v) (localIndex v) j < 58 then
    58*(side v).val + StoppedCapDuals.upper (side v) (localIndex v) j else 255

def graph : SimpleGraph (Fin 116) := forwardGraph upper
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel (forwardGraph upper).Adj)

theorem higher (v : Fin 116) (j : Fin 3) (h : upper v j < 116) : v.val < upper v j := by
  by_cases ht : StoppedCapDuals.upper (side v) (localIndex v) j < 58
  · simp only [upper, ite_eq_left ht] at h ⊢
    have hl := higher_checked (side v) (localIndex v) j ht
    have hv := value_split v
    omega
  · simp only [upper, ite_eq_right ht] at h
    omega

theorem edge_split (u v : Fin 116) : graph.Adj u v ↔
    side u = side v ∧ (StoppedCapDuals.graph (side u)).Adj (localIndex u) (localIndex v) := by
  constructor
  · intro h
    have hu := value_split u
    have hv := value_split v
    obtain ⟨j, hj⟩ := h.2
    rcases hj with hj | hj
    · have ht : StoppedCapDuals.upper (side u) (localIndex u) j < 58 := by
        by_contra ht
        simp only [upper, ite_eq_right ht] at hj
        have := v.isLt
        omega
      have he : 58*(side u).val + StoppedCapDuals.upper (side u) (localIndex u) j = v.val := by
        simpa only [upper, ite_eq_left ht] using hj
      have hs : side u = side v := by apply Fin.ext; have := (localIndex v).isLt; omega
      have hl : StoppedCapDuals.upper (side u) (localIndex u) j = (localIndex v).val := by
        have := congrArg Fin.val hs
        omega
      refine ⟨hs, ?_, j, Or.inl hl⟩
      intro same
      exact h.1 (by rw [← pack_split u, ← pack_split v, hs, same])
    · have ht : StoppedCapDuals.upper (side v) (localIndex v) j < 58 := by
        by_contra ht
        simp only [upper, ite_eq_right ht] at hj
        have := u.isLt
        omega
      have he : 58*(side v).val + StoppedCapDuals.upper (side v) (localIndex v) j = u.val := by
        simpa only [upper, ite_eq_left ht] using hj
      have hs : side u = side v := by apply Fin.ext; have := (localIndex u).isLt; omega
      have hl : StoppedCapDuals.upper (side u) (localIndex v) j = (localIndex u).val := by
        rw [hs]
        have := congrArg Fin.val hs
        omega
      refine ⟨hs, ?_, j, Or.inr hl⟩
      intro same
      exact h.1 (by rw [← pack_split u, ← pack_split v, hs, same])
  · rintro ⟨hs, hn, j, hj⟩
    have hu := value_split u
    have hv := value_split v
    have hsv := congrArg Fin.val hs
    refine ⟨?_, j, ?_⟩
    · intro he
      exact hn (congrArg localIndex he)
    · rcases hj with hj | hj
      · left
        have ht : StoppedCapDuals.upper (side u) (localIndex u) j < 58 := hj ▸ (localIndex v).isLt
        simp only [upper, ite_eq_left ht]
        omega
      · right
        have hj' : StoppedCapDuals.upper (side v) (localIndex v) j = (localIndex u).val := by
          simpa only [hs] using hj
        have ht : StoppedCapDuals.upper (side v) (localIndex v) j < 58 := hj' ▸ (localIndex u).isLt
        simp only [upper, ite_eq_left ht]
        omega

theorem edge_pack (s : Fin 2) {u v : Fin 58}
    (h : (StoppedCapDuals.graph s).Adj u v) : graph.Adj (pack s u) (pack s v) := by
  apply (edge_split _ _).mpr
  simp only [side_pack, local_pack]
  exact ⟨trivial, h⟩

def face (v : Fin 116) : Fin 116 := StoppedCapDuals.face (side v) (localIndex v)

def indexOf (f : Fin 116) : Fin 116 :=
  if StoppedCapDuals.indexOf 0 f < 58 then pack 0 (localFace 0 f) else pack 1 (localFace 1 f)

theorem inverse_checked :
    (∀ v : Fin 116, indexOf (face v) = v) ∧
    (∀ f : Fin 116, face (indexOf f) = f) ∧
    (∀ s : Fin 2, ∀ f : Fin 116, StoppedCapDuals.indexOf s f < 58 →
      indexOf f = pack s (localFace s f)) := by
  have h1 := allChecked_sound (fun v : Fin 116 => indexOf (face v) = v) (by decide +kernel)
  have h2 := allChecked_sound (fun f : Fin 116 => face (indexOf f) = f) (by decide +kernel)
  have h3 := allChecked_sound (fun x : Fin 2 × Fin 116 => StoppedCapDuals.indexOf x.1 x.2 < 58 →
      indexOf x.2 = pack x.1 (localFace x.1 x.2)) (by decide +kernel)
  exact ⟨h1, h2, fun s f => h3 (s, f)⟩

def faces : Fin 116 ≃ Fin 116 where
  toFun := face
  invFun := indexOf
  left_inv := inverse_checked.1
  right_inv := inverse_checked.2.1

/-- All proper joint inputs are connected by actual component histories. -/
theorem connected (C D : graph.Coloring Color) : D ∈ graph.KempeClosure C :=
  forward_connected upper higher (by decide +kernel) C D

end Mettapedia.GraphTheory.FourColor.StoppedCapDualJoin
