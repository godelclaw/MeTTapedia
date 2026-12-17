import Mettapedia.Combinatorics.WitnessRigidity.AccessPolynomial

/-!
# Shared exceptions to a degree bound on the writer

Even a dense polynomial decoder, with arbitrary sharing of the high
degree cells across every output, must pay for those cells. Here the
two types of cells are disjoint parts of one binary code. All degrees
of the writer are measured only on the promised inputs.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] {n e d : ℕ}

theorem advice {c : Ball I n → Finset J} {g : I → Finset (J ⊕ H) → F}
    (cheap : EncodesAt (bits F Subtype.val) c e)
    (deg : ∀ i, DegreeLE (g i) d)
    (ok : ∀ x, ∃ h, ∀ i, g i ((c x).disjSum h) = bit F i x.val)
    (pos : 0 < Fintype.card I)
    (short : 5*Fintype.card J+15*Fintype.card H ≤ 4*Fintype.card I)
    (pd : 0 < d) :
    n < (Fintype.card H+1)*(1+charge H d*(e+e)) := by
  by_contra! h
  have large : 1 ≤ charge H d := by
    have le := single_le_sum (f := fun T : Finset H => d-#T)
      (fun _ _ => Nat.zero_le _) (mem_univ (∅ : Finset H))
    exact le_trans (by simpa using (show 1 ≤ d from pd) : 1 ≤ d-#(∅ : Finset H)) le
  have b : e+e ≤ n := by
    have le := Nat.le_mul_of_pos_left (1+charge H d*(e+e)) (Nat.succ_pos (Fintype.card H))
    have y := Nat.le_mul_of_pos_left (e+e) large
    exact y.trans ((Nat.le_add_left _ _).trans (le.trans h))
  obtain ⟨z,hz,eq⟩ := writer_extends cheap
    (ball_determines F fun x hx => ⟨⟨x,hx.trans b⟩,rfl⟩)
  have p : Costs (bits F id) (bit F) z
      (fun i a u => g i (a.disjSum u)) 1 (charge H d*(e+e)) := by
    refine ⟨fun i => Local.binary (read_bit F id i) ?_,fun i => polynomial_chart (deg i) hz⟩
    exact fun x => by by_cases m : i ∈ x <;> simp [bit,m]
  have rev : Reveals (bit F : I → Finset I → F) := by
    intro i x y v
    simpa [bit] using (congrArg (· = (1:F)) v).to_iff
  apply h.not_gt
  refine p.bits (complete_ball F I n) rev pos
    (by simpa [Fintype.card_finset] using card_le_univ (univ.image z)) short
    (by simp [Fintype.card_finset]) (fun x hx => ?_)
  rw [show z x = c ⟨x,hx⟩ from eq ⟨x,hx⟩]
  exact ok ⟨x,hx⟩

theorem exceptions {c : Ball I n → Finset (J ⊕ H)}
    (cheap : EncodesAt (bits F Subtype.val) (fun x => (c x).toLeft) e)
    (dec : Decodes (bits F Subtype.val) c d)
    (pos : 0 < Fintype.card I)
    (short : 5*Fintype.card J+15*Fintype.card H ≤ 4*Fintype.card I)
    (pd : 0 < d) :
    n < (Fintype.card H+1)*(1+charge H d*(e+e)) := by
  choose g deg eq using (fun i => dec.polynomials
    (f := fun x => bit F i x.val) ⟨i,rfl⟩)
  refine advice cheap deg (fun x => ⟨(c x).toRight,fun i => ?_⟩) pos short pd
  simp [eq,toLeft_disjSum_toRight]

theorem quadratic_exceptions {c : Ball I n → Finset (J ⊕ H)}
    (cheap : EncodesAt (bits F Subtype.val) (fun x => (c x).toLeft) e)
    (dec : Decodes (bits F Subtype.val) c 2)
    (pos : 0 < Fintype.card I)
    (short : 5*Fintype.card J+15*Fintype.card H ≤ 4*Fintype.card I) :
    n < (Fintype.card H+1)*(1+(2+Fintype.card H)*(e+e)) := by
  simpa only [charge_two] using exceptions cheap dec pos short (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.Access
