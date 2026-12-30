import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryClosed

/-!
# The information still in use across a state on accepting runs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type*} {a : A} {r : Bits I → ℕ → A}

/-- The state label can include extra information about the history.
Both requirements only concern words that the program accepts. -/
structure Online (M : Machine I Q) (r : Bits I → ℕ → A) : Prop where
  state : ∀ {x y t u}, Wins M x → Wins M y → r x t = r y u →
    atState M x t = atState M y u
  stable : ∀ {x t}, Wins M x → ∀ y, after M x t y →
    r (pin M x t y) t = r x t

theorem states (M : Machine I Q) : Online M (atState M) :=
  ⟨fun _ _ h => h,fun _ _ _ => (replay ..).2⟩

def Before (M : Machine I Q) (r : Bits I → ℕ → A) (a : A) (i : I) :=
  ∃ x t, Wins M x ∧ r x t = a ∧ i ∈ seen M x t

def Later (M : Machine I Q) (r : Bits I → ℕ → A) (a : A) (i : I) :=
  ∃ x t u, Wins M x ∧ r x t = a ∧ i ∈ SkipProgram.read M x (atState M x t) u

def Crosses (M : Machine I Q) (r : Bits I → ℕ → A) (a : A) (i : I) :=
  Before M r a i ∧ Later M r a i

def trit (M : Machine I Q) (x : Bits I) (t : ℕ) (i : I) : Option Bool :=
  if i ∈ seen M x t then some (x i) else none

theorem trit_eq (h : trit M x t i = trit M y u i) (z : Bits I) :
    pin M x t z i = pin M y u z i := by
  by_cases hx : i ∈ seen M x t <;> by_cases hy : i ∈ seen M y u <;>
    simp [trit,pin,hx,hy] at h ⊢
  exact h

theorem Online.pass (hr : Online M r) (hx : Wins M x) (hy : Wins M y)
    (ht : r x t = a) (hu : r y u = a)
    (he : ∀ i, Crosses M r a i → trit M x t i = trit M y u i)
    (hw : after M x t z) : after M y u z := by
  have ha := hr.state hx hy (ht.trans hu.symm)
  obtain ⟨n,hn⟩ := (resume M (pin M x t z) t).mp hw
  apply (resume M (pin M y u z) u).mpr
  rw [(replay ..).2,← ha]
  rw [(replay ..).2] at hn
  refine ⟨n,?_⟩
  suffices hh : Agrees (pin M x t z) (pin M y u z)
      (SkipProgram.read M (pin M x t z) (atState M x t) n) by
    rwa [(trace_eq hh).2]
  intro i hi
  have hl : Later M r a i := ⟨pin M x t z,t,n,hw,
    (hr.stable hx z hw).trans ht,by rwa [(replay ..).2]⟩
  by_cases hb : Before M r a i
  · exact (trit_eq (he i ⟨hb,hl⟩) z).symm
  have h₁ : i ∉ seen M x t := fun h => hb ⟨x,t,hx,ht,h⟩
  have h₂ : i ∉ seen M y u := fun h => hb ⟨y,u,hy,hu,h⟩
  simp [pin,h₁,h₂]

theorem Online.merge (hr : Online M r) (hx : Wins M x) (hy : Wins M y)
    (ht : r x t = a) (hu : r y u = a)
    (he : ∀ i, Crosses M r a i → trit M x t i = trit M y u i) :
    after M x t = after M y u := by
  funext z
  exact propext ⟨hr.pass hx hy ht hu he,hr.pass hy hx hu ht fun i hi => (he i hi).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
