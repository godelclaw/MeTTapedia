import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceConfidence

/-!
# Existence of a deterministic selector with one full pass
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z : Type*} {r : ℕ} {f : (I → Bool) → Bool}
variable {p : W → Strategy I (Option Bool)}
variable [Fintype W] [Fintype I] [DecidableEq I] {d : ℕ}
def collect (a : (I → Bool) → W) (x : I → Bool) : List I → Strategy I W
  | [] => .stop (a x)
  | i :: l => .ask i (fun b => collect a (Function.update x i b) l)

omit [Fintype W] [Fintype I] in
theorem collect_spec (a : (I → Bool) → W) (l : List I) (x y : I → Bool)
    (hy : ∀ i ∉ l, y i = x i) : run x (collect a y l) = (l,a x) := by
  induction l generalizing y with
  | nil =>
    have hh : y = x := funext fun i => hy i (by simp)
    rw [hh]
    rfl
  | cons i l ih =>
    have hh : ∀ j ∉ l, Function.update y i (x i) j = x j := by
      intro j hj
      by_cases he : j = i
      · simp [he]
      rw [Function.update_of_ne he,hy j (by simp [he,hj])]
    simp only [collect,run,ih _ hh]

theorem possible (hd : Dense p d) (hd' : 0 < d) :
    ∃ q : Strategy I W, ∀ x, works p x (answer q x) ∧ paid q x = Fintype.card I := by
  have he (x : I → Bool) : ∃ w, works p x w := by
    obtain ⟨w,hw⟩ := card_pos.mp (hd'.trans_le (hd x))
    exact ⟨w,(mem_filter.mp hw).2⟩
  choose a ha using he
  refine ⟨collect a (fun _ => false) univ.toList,fun x => ?_⟩
  have hh := collect_spec a univ.toList x (fun _ => false) (by simp)
  simp [answer,paid,hh,ha]

theorem quantitative :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)),
      Fintype.card I = 1048576 ∧ Fintype.card W = 1048576 ∧
      Certificates f p 524289 76543 ∧
      (∀ q : Strategy I W, (∀ x, works p x (answer q x)) →
        ∃ x, 972033 ≤ (run x q).1.toFinset.card) ∧
      (∀ b, 14 ≤ (levels p f b).card) ∧
      (∀ s : W → Finset I, Fixed p s → ∃ a, 524289 ≤ (s a).card) := by
  obtain ⟨I,W,_,_,_,f,p,hi,hw,hp,hl⟩ := million
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by rw [hi]; decide)
  refine ⟨I,W,inferInstance,inferInstance,inferInstance,f,p,hi,hw,hp,hl,?_,?_⟩
  · intro b
    have hh := spectrum hp (by decide) b
    rw [hi] at hh
    omega
  intro s hs
  by_contra! h
  have hh := fixed_width hp.all hp.accurate hp.many hs
    (r := 524288) (fun a => Nat.le_of_lt_succ (h a))
  rw [hi,hw] at hh
  omega

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
