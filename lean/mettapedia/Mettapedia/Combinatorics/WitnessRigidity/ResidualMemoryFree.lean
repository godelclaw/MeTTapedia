import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryScheme

/-!
# Global read-once computations and their exact residuals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

def Free (M : Machine I Q) :=
  ∀ x t i, M.query (atState M x t) = some i → i ∉ seen M x t

theorem following (M : Machine I Q) (x : Bits I) (t : ℕ) :
    atState M x (t+1) = step M x (atState M x t) := Function.iterate_succ_apply' ..

theorem Free.separate (h : Free M) (x : Bits I) (t : ℕ) (y : Bits I) (u : ℕ) :
    run M (pin M x t y) (atState M x t) u = run M y (atState M x t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    let z := pin M x t y
    let q := run M z (atState M x t) u
    have e : q = atState M z (t+u) := by
      unfold q atState
      rw [split_run,show run M z M.start t = _ from (replay M x t y).2]
      rfl
    simp only [run] at ih
    simp only [run,Function.iterate_succ_apply',← ih]
    change step M z q = step M y q
    cases he : M.query q with
    | none => simp [step,he]
    | some i =>
      have hn : i ∉ seen M x t := by
        intro hi
        apply h z (t+u) i (e ▸ he)
        unfold seen
        rw [split_read]
        exact mem_union_left _ (by rwa [show SkipProgram.read M z M.start t = _ from
          (replay M x t y).1])
      simp [step,he,show z i = y i by simp [z,pin,hn]]

theorem Free.resume (h : Free M) (x : Bits I) (t : ℕ) :
    after M x t = fun y => ∃ u, accept M (run M y (atState M x t) u) := by
  funext y
  unfold after
  rw [propext (ResidualMemory.resume M _ t),(replay ..).2]
  simp only [h.separate]

theorem Free.count [Fintype I] [Fintype Q] (h : Free M) :
    Fintype.card (bank M) ≤ Fintype.card Q := by
  let eval (q : Q) : Test I := fun y => ∃ u, accept M (run M y q u)
  have he (f : bank M) : ∃ q, f.val = eval q := by
    obtain ⟨x,t,hx⟩ := f.property
    exact ⟨atState M x t,hx.trans (h.resume x t)⟩
  choose r hr using he
  exact Fintype.card_le_of_injective r (fun f g hfg =>
    Subtype.ext ((hr f).trans ((congrArg eval hfg).trans (hr g).symm)))

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
