import Mettapedia.Combinatorics.WitnessRigidity.Contingent

/-!
# Transferring a strategy unchanged

Two systems can have different hidden states and the same public
interface. A first action is usable when it heads at least one successful
plan. Each report then admits every successful continuation for that
report, independently of the choices made at other reports.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

variable {X Y Z A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W) (s : Set X)

/-- At least one successful plan issues this action first. -/
def usable (n : ℕ) (a : A) :=
  ∃ k, n = k+1 ∧ ∃ c : O → Plan A O W k, M.solves s (.move a c)

@[simp] theorem unusable_zero (a : A) : ¬ M.usable s 0 a := by
  simp [usable]

theorem usable_succ (a : A) :
    M.usable s (n+1) a ↔ (∀ x ∈ s, M.enabled x a) ∧ ∀ o, M.wins (M.post s a o) n := by
  constructor
  · rintro ⟨k,eq,c,h⟩
    cases Nat.succ.inj eq
    rw [M.solves_move] at h
    exact ⟨h.1,fun o => ⟨_,h.2 o⟩⟩
  · rintro ⟨live,ok⟩
    choose c hc using ok
    exact ⟨n,rfl,c,(M.solves_move ..).mpr ⟨live,hc⟩⟩

/-- Replace one continuation while preserving all the others. -/
theorem splice {a : A} (ok : M.usable s (n+1) a)
    (o : O) {q : Plan A O W n} (hq : M.solves (M.post s a o) q) :
    ∃ c : O → Plan A O W n, M.solves s (.move a c) ∧ c o = q := by
  classical
  obtain ⟨live,win⟩ := (M.usable_succ ..).mp ok
  choose c hc using win
  refine ⟨Function.update c o q,(M.solves_move ..).mpr ⟨live,?_⟩,by simp⟩
  intro o'
  by_cases e : o' = o
  · subst o'
    simpa
  simpa [e] using hc o'

end System

namespace Policy

variable {M : System X A O W} {N : System Y A O W} {B : System Z A O W}
  {s : Set X} {t : Set Y} {u : Set Z}

def transfer (M : System X A O W) (s : Set X) (N : System Y A O W) (t : Set Y) (n : ℕ) :=
  ∀ q : Plan A O W n, M.solves s q → N.solves t q

theorem trans (h : transfer M s N t n) (k : transfer N t B u n) :
    transfer M s B u n := fun q hq => k q (h q hq)

theorem finish (h : transfer M s N t n) (w : W) (ok : ∀ x ∈ s, M.accept x w) :
    ∀ y ∈ t, N.accept y w :=
  h (.finish w) ok

theorem action (h : transfer M s N t n) (a : A) (ok : M.usable s n a) :
    N.usable t n a := by
  obtain ⟨k,rfl,c,hc⟩ := ok
  exact ⟨k,rfl,c,h _ hc⟩

theorem branch (h : transfer M s N t (n+1)) {a : A} (ok : M.usable s (n+1) a) (o : O) :
    transfer M (M.post s a o) N (N.post t a o) n := by
  intro q hq
  obtain ⟨c,hc,e⟩ := M.splice s ok o hq
  rw [← e]
  exact ((N.solves_move ..).mp (h _ hc)).2 o

theorem succ :
    transfer M s N t (n+1) ↔
      (∀ w, (∀ x ∈ s, M.accept x w) → ∀ y ∈ t, N.accept y w) ∧
      ∀ a, M.usable s (n+1) a →
        (∀ y ∈ t, N.enabled y a) ∧
        ∀ o, transfer M (M.post s a o) N (N.post t a o) n := by
  constructor
  · intro h
    exact ⟨finish h,fun a ok =>
      ⟨((N.usable_succ ..).mp (action h a ok)).1,branch h ok⟩⟩
  · rintro ⟨end',step⟩ q good
    cases q with
    | finish w => exact end' w good
    | move a c =>
      obtain ⟨enabled,next⟩ := step a ⟨n,rfl,c,good⟩
      exact (N.solves_move ..).mpr
        ⟨enabled,fun o => next o _ (((M.solves_move ..).mp good).2 o)⟩

end Policy
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
