import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFull

/-!
# Actual costs under renaming and a deadline
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z J : Type*} {r : ℕ}
def paid (t : Strategy I O) (x : I → Bool) := (run x t).1.length
def answer (t : Strategy I O) (x : I → Bool) := (run x t).2

def rename (u : I → J) : Strategy I O → Strategy J O
  | .stop a => .stop a
  | .ask i next => .ask (u i) (fun b => rename u (next b))

theorem renamed (u : I → J) (t : Strategy I O) (x : J → Bool) :
    run x (rename u t) = ((run (x ∘ u) t).1.map u,answer t (x ∘ u)) := by
  induction t with
  | stop => rfl
  | ask i next ih => simp [rename,run,ih,answer]

theorem paid_rename (u : I → J) (t : Strategy I O) (x : J → Bool) :
    paid (rename u t) x = paid t (x ∘ u) := by simp [paid,renamed]

theorem answer_rename (u : I → J) (t : Strategy I O) (x : J → Bool) :
    answer (rename u t) x = answer t (x ∘ u) := by simp [answer,renamed]

def limit : ℕ → Strategy I O → Strategy I (Option O)
  | _, .stop a => .stop (some a)
  | 0, .ask _ _ => .stop none
  | k+1, .ask i next => .ask i (fun b => limit k (next b))

theorem deadline (t : Strategy I O) (r : ℕ) (x : I → Bool) :
    paid (limit r t) x = min (paid t x) r ∧
    answer (limit r t) x = (if paid t x ≤ r then some (answer t x) else none) := by
  induction t generalizing r with
  | stop a => simp [limit,paid,answer,run]
  | ask i next ih =>
    cases r with
    | zero => simp [limit,paid,answer,run]
    | succ r =>
      have h := ih (x i) r
      simp only [limit,paid,answer,run,List.length_cons,Nat.succ_le_succ_iff] at h ⊢
      exact ⟨by omega,h.2⟩

def good (p : W → Strategy I O) (r : ℕ) (x : I → Bool) (a : W) := paid (p a) x ≤ r

theorem check (p : W → Strategy I O) (r : ℕ) (x : I → Bool) (a : W) :
    paid (limit r (p a)) x ≤ r ∧
    ((answer (limit r (p a)) x).isSome = true ↔ good p r x a) := by
  rw [(deadline ..).1,(deadline ..).2]
  refine ⟨min_le_right _ _,?_⟩
  by_cases h : paid (p a) x ≤ r <;> simp [h,good]

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
