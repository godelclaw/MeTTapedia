import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceRate

/-!
# More than half of all names work, yet selecting one can require almost every bit
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z : Type*} {r : ℕ} {f : (I → Bool) → Bool}
variable {p : W → Strategy I (Option Bool)}
variable [Fintype W] [Fintype I] [DecidableEq I] {d : ℕ}
structure Certificates (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool))
    (d r : ℕ) : Prop where
  all : Full f
  accurate : Exact f p
  width : Budget p r
  many : Dense p d

theorem exists_certificates (h : ℕ) :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)),
      Fintype.card I = 2^h ∧ Fintype.card W = 2^h ∧
        Certificates f p (2^h/2+1) (budget h) := by
  obtain ⟨I,W,_,_,_,f,p,hi,hw,hf,hp⟩ := family h
  exact ⟨I,W,inferInstance,inferInstance,inferInstance,f,fun a => limit (budget h) (p a),
    hi,hw,hf,limit_exact hp.ok _,limit_budget _ _,dense h hw hp⟩

theorem bound (h : Certificates f p d r)
    (q : Strategy I W) (hq : ∀ x, works p x (answer q x)) :
    ∃ x, Fintype.card I - r ≤ (run x q).1.toFinset.card := by
  obtain ⟨x,hx⟩ := selection h.all h.accurate h.width q hq
  exact ⟨x,Nat.sub_le_iff_le_add.mpr hx⟩

theorem unbounded (c : ℕ) :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)) (r : ℕ),
      Fintype.card I = Fintype.card W ∧
      Certificates f p (Fintype.card W / 2 + 1) r ∧
      (∀ q : Strategy I W, (∀ x, works p x (answer q x)) →
        ∃ x, c * r < (run x q).1.toFinset.card) ∧
      (∀ s : W → Finset I, Fixed p s → ∃ a, c * r < (s a).card) := by
  obtain ⟨h,hh⟩ := ratio (2*c+1)
  obtain ⟨I,W,_,_,_,f,p,hi,hw,hp⟩ := exists_certificates h
  refine ⟨I,W,inferInstance,inferInstance,inferInstance,f,p,budget h,hi.trans hw.symm,?_,?_,?_⟩
  · rwa [hw]
  · intro q hq
    obtain ⟨x,hx⟩ := bound hp q hq
    rw [hi] at hx
    refine ⟨x,?_⟩
    rw [add_mul,one_mul,mul_assoc] at hh
    omega
  intro s hs
  by_contra! hsmall
  have he := fixed_width hp.all hp.accurate hp.many hs hsmall
  rw [hi,hw] at he
  have hl := Nat.le_of_mul_le_mul_left he (by positivity)
  rw [add_mul,one_mul,mul_assoc] at hh
  omega

theorem million :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)),
      Fintype.card I = 1048576 ∧ Fintype.card W = 1048576 ∧
      Certificates f p 524289 76543 ∧
      ∀ q : Strategy I W, (∀ x, works p x (answer q x)) →
        ∃ x, 972033 ≤ (run x q).1.toFinset.card := by
  obtain ⟨I,W,_,_,_,f,p,hi,hw,hp⟩ := exists_certificates 20
  have hb : budget 20 = 76543 := by decide
  rw [hb] at hp
  refine ⟨I,W,inferInstance,inferInstance,inferInstance,f,p,hi,hw,hp,fun q hq => ?_⟩
  have hh := bound hp q hq
  rw [hi] at hh
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
