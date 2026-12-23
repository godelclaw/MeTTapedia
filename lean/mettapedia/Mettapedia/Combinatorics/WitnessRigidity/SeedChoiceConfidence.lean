import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceSpectrum

/-!
# Near certainty for a random candidate versus guaranteed selection
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W J : Type*} {f : (I → Bool) → Bool} {p : W → Strategy I Bool}
variable [Fintype W] {a b : ℕ}
theorem large (h : ℕ) : 2^h ≤ (totals h).1 ∧ 2^h ≤ (totals h).2 := by
  induction h with
  | zero => simp [totals]
  | succ h ih =>
    rw [pow_succ]
    simp only [totals]
    omega

theorem positive (h : ℕ) : 1 ≤ budget h := by
  rw [budget,Nat.le_div_iff_mul_le (by positivity),one_mul]
  have hl : 2^h ≤ largest h := (large h).1.trans (le_max_left ..)
  omega

theorem confidence (h : ℕ) (hw : Fintype.card W = 2^h)
    (hp : Profile f p (totals h).1 (totals h).2) (c : ℕ) :
    Dense (fun a => limit ((c+1) * budget h) (p a)) (2^h - 2^h / (c+1)) := by
  intro x
  have hh := (overrun p x ((c+1) * budget h)).trans (uniform hp x)
  rw [hw] at hh
  have hu : 2 * largest h < (budget h + 1) * 2^h :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  let b := 2^h - count (fun a => limit ((c+1) * budget h) (p a)) x
  have ha : b * (c+1) * (2 * budget h) ≤ 2 * largest h :=
    calc
      _ = 2 * (b * ((c+1) * budget h)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left b (Nat.le_succ _)).trans hh)
  have he : b * (c+1) < 2^h := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 * budget h)
    apply (ha.trans_lt hu).trans_le
    rw [mul_comm (2^h)]
    exact Nat.mul_le_mul_right _ (by have := positive h; omega)
  have hn := (Nat.le_div_iff_mul_le (by omega : 0 < c+1)).mpr he.le
  unfold b at hn
  omega

theorem confident (c : ℕ) :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)) (r : ℕ),
      Fintype.card I = Fintype.card W ∧ (c+1)*r < Fintype.card I ∧
      Certificates f p (Fintype.card W - Fintype.card W/(c+1)) r ∧
      (∀ q : Strategy I W, (∀ x, works p x (answer q x)) →
        ∃ x, c * r < (run x q).1.toFinset.card) := by
  obtain ⟨h,hh⟩ := ratio ((c+1)*(c+1))
  rw [mul_assoc] at hh
  obtain ⟨I,W,_,_,_,f,p,hi,hw,hf,hp⟩ := family h
  let r := (c+1) * budget h
  have he : Certificates f (fun w => limit r (p w)) (2^h - 2^h / (c+1)) r :=
    ⟨hf,limit_exact hp.ok _,limit_budget _ _,confidence h hw hp c⟩
  have hr : (c+1)*r < Fintype.card I := hh.trans_eq hi.symm
  refine ⟨I,W,inferInstance,inferInstance,inferInstance,f,fun w => limit r (p w),r,
    hi.trans hw.symm,hr,by rwa [hw],?_⟩
  intro q hq
  obtain ⟨x,hx⟩ := bound he q hq
  rw [add_mul,one_mul] at hr
  exact ⟨x,by omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
