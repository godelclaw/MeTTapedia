import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterProbe

/-!
# Test products are restrictions of normalized codewords
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

universe u v
open CubicTest

variable {J : Type u} [Fintype J] {L : List (Probe.{u,u} J)}
variable {P Q : Code J} {p q : J} {b c a : J → ℚ}

def Realizes (P : Code J) (p : J) (a : J → ℚ) (L : List (Probe.{u,u} J)) :=
  ∀ f, Form L f → ∃ x ∈ P, x p = 1 ∧ ∀ i ∈ Ordinary p, x i = a i * f i

theorem realizes_empty (p : J) : Realizes 1 p 1 [] := by
  rintro f hf
  have e : f = 1 := hf
  exact ⟨1,Submodule.one_le.mp le_rfl,rfl,by simp [e]⟩

theorem Chart.cons (h : Chart P p a) (hq : q ≠ p) (e : Realizes Q p b L) :
    Realizes (P*Q) p (a*b) (h.probe hq :: L) := by
  rintro _ ⟨f,g,hf,hg,rfl⟩
  obtain ⟨x,hx,xp,xv⟩ := h.test hq hf
  obtain ⟨y,hy,yp,yv⟩ := e g hg
  refine ⟨x*y,mul_mem_mul hx hy,by rw [Pi.mul_apply,xp,yp,one_mul],?_⟩
  intro i hi
  simp only [Pi.mul_apply,xv i hi,yv i hi]
  ring

theorem residual (ne : w o ≠ 0) (h : tally w univ x = 0) (one : x o = 1)
    (st : s ⊆ Ordinary o) (z : ∀ i ∈ Ordinary o \ s, x i = 0) :
    tally ((-w o)⁻¹ • w) s x = 1 := by
  have eq : tally w (Ordinary o) x + w o = 0 := by
    rw [tally_sum,← mul_one (w o),← one,Ordinary,sum_erase_add _ _ (mem_univ o)]
    exact h
  have same := tally_on w st (fun i hi n => z _ (mem_sdiff.mpr ⟨hi,n⟩))
  rw [tally_scalar,← same,eq_neg_of_add_eq_zero_left eq,inv_mul_cancel₀ (neg_ne_zero.mpr ne)]

theorem Realizes.costs (e : Realizes P p a L) (ne : b p ≠ 0)
    (h : Orth b univ Q P) {t : Finset J} (st : t ⊆ Ordinary p)
    (d : Detect Q (Ordinary p \ t) p) : Costs t L := by
  obtain ⟨x,hx,one⟩ := d.unit
  obtain ⟨m,z⟩ := mem_cut.mp hx
  refine ⟨((-b p)⁻¹ • b)*(x*a),?_⟩
  intro f hf
  obtain ⟨y,hy,yp,eq⟩ := e _ hf
  have r := residual ne (h x m y hy) (by rw [Pi.mul_apply,one,yp,one_mul]) st
    (by intro i hi; rw [Pi.mul_apply,z i hi,zero_mul])
  change tally _ t f = 1
  rw [← tally_mul,← r]
  apply tally_same
  intro i hi
  simp only [Pi.mul_apply,eq i (st hi),mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
