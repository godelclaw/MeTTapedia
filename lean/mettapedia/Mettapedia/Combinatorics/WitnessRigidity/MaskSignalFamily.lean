import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalOrder

/-!
# Observation and construction thresholds for the unbounded family
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
open MaskPrice MaskPrice.TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p f : Word G → Bool} {ψ : Equiv.Perm G}

def Separation (f g : Word G → Bool) (k : ℕ) :=
  FirstAt f g k ∧ FirstAt (observed f 2) (observed g 2) k ∧
    FirstAt (multiplicity f 2) (multiplicity g 2) (k+2)

theorem sites (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card (Site G) = 2 * (Fintype.card G - 1) := by
  simp [Site,NZ,Ne,Fintype.card_subtype_compl,two_mul]

theorem comparison (hp : Alternates p) {a : NZ G} {r b : ℕ} (hr : 1 < r)
    (h : Comparison p ψ a r b) {k : ℕ} (hk : 2*k + 2 = Fintype.card (Site G))
    (hpos : 0 < k) : Separation (test (Equiv.refl G) p) (test ψ p) k := by
  have hn : test (Equiv.refl G) p ≠ test ψ p := by
    intro he
    obtain ⟨s,hs⟩ := h.base_fixed.2
    rw [he] at hs
    have hh := hs.symm.trans_le (h.changed_fixed.1 s)
    exact (by simpa using Nat.mul_lt_mul_of_pos_right hr h.pos : b < r*b).not_ge hh
  obtain ⟨j,hj,hv,hw⟩ := thresholds hp h.base.2 h.changed.2 h.base.1 h.changed.1
    (by decide) (by omega) hn
  have he : j = k := by omega
  subst j
  exact ⟨hv,joint_threshold hp h.base.2 h.changed.2 h.base.1 h.changed.1
    (by decide) hk hv,hw⟩

open MaskPrice.TwoHalves.Twist

theorem family (r : ℕ) (hr : 0 < r) :
    ∃ (p : Word (Mix (V r)) → Bool) (b : ℕ), Alternates p ∧
      Comparison p (twist (V r)) (axis (V r)) (4^r) b ∧
      Separation (test (Equiv.refl _) p) (test (twist (V r)) p) (2 * 4^r - 2) := by
  obtain ⟨p,b,hp,h⟩ := gap r
  have he : 1 < 4^r := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨p,b,hp,h,comparison hp he h ?_ (by omega)⟩
  rw [sites,group_size]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
