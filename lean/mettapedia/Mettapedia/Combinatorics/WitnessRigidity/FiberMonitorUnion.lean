import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryHost
import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorBound

/-!
# A coverage inequality for overlapping advice cells
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

/-- The semantics of a single branch of a union. -/
def Fits (f : Test I) (q : ℕ) :=
  ∃ (B : Type) (_ : Fintype B) (P : Machine I B), Free P ∧ Wins P = f ∧ Fintype.card B ≤ q

theorem Fits.rare (h : Fits f (2^(3*l+1))) (hh : Hard G side l)
    (hu : ∀ x, f x → Allowed G x) :
    2^l * (seeds G side f).card ≤ Fintype.card (Word I) := by
  obtain ⟨B,_,P,hp,rfl,hb⟩ := h
  exact hh.rare _ _ hu (hp.count.trans hb)

theorem Fits.check (h : Fits f q) (hg : Width g b) (hb : volume (Fintype.card I) q*b ≤ r) :
    Fits (fun x => f x ∧ g x) r := by
  obtain ⟨B,_,P,hp,rfl,hc⟩ := h
  obtain ⟨Q,_,M,hm,he,ht⟩ := free_product hp hg And
  refine ⟨Q,inferInstance,M,hm,he,ht.trans (le_trans ?_ hb)⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)

variable [Fintype A] {branch : A → Test I}

theorem mass (hh : Hard G side l) (hu : ∀ a x, branch a x → Allowed G x)
    (hp : ∀ a, Fits (branch a) (2^(3*l+1))) :
    2^l * (seeds G side (fun x => ∃ a, branch a x)).card ≤
      Fintype.card A * Fintype.card (Word I) := by
  have he : seeds G side (fun x => ∃ a, branch a x) =
      univ.biUnion (fun a => seeds G side (branch a)) := by ext; simp [seeds]
  rw [he]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun a _ => (hp a).rare hh (hu a))).trans_eq (by simp)

theorem cover (hh : Hard G side l) (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hc : ∀ x, Legal G x → ∃ a, branch a x)
    (hu : ∀ a x, branch a x → Allowed G x)
    (hp : ∀ a, Fits (branch a) (2^(3*l+1))) : 2^l ≤ Fintype.card A := by
  have he : seeds G side (fun x => ∃ a, branch a x) = univ := by
    ext x; simp [seeds,hc _ (legal_draw hs ha x)]
  have hw := mass hh hu hp
  rw [he,card_univ] at hw
  exact Nat.le_of_mul_le_mul_right hw Fintype.card_pos
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
