import Mettapedia.Combinatorics.WitnessRigidity.SharedNotVerifier

/-!
# Monotone phase indices for constructing a single shared witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {e : W → J → Bool}

structure Schedule (R : X → W → Prop) (n : ℕ) where
  pick : X → W
  level : X → ℕ
  valid : ∀ x, R x (pick x)
  bound : ∀ x, level x < n
  rise : Monotone level
  agree : ∀ ⦃x y⦄, x ≤ y → level x = level y → pick x = pick y

def Selects (S : Pool X) (e : W → J → Bool) (R : X → W → Prop) (k : ℕ) :=
  ∃ f : X → W, (∀ x, R x (f x)) ∧ Computes (fun x => e (f x)) S k

theorem select_iff [Fintype X] [Fintype J] (hs : OrderReads S) (he : Code e) :
    Selects S e R k ↔ Nonempty (Schedule R (2^k)) := by
  constructor
  · rintro ⟨f,hf,hc⟩
    rw [computes_iff,show Seen S = (· ≤ ·) from hs] at hc
    obtain ⟨a,ha,hm⟩ := hc
    exact ⟨f,a,hf,ha,fun _ _ h => (hm h).1,fun _ _ h e => he.separate ((hm h).2 e)⟩
  · rintro ⟨s⟩
    refine ⟨s.pick,s.valid,?_⟩
    rw [computes_iff,show Seen S = (· ≤ ·) from hs]
    exact ⟨s.level,s.bound,fun _ _ h => ⟨s.rise h,fun hh => (congrArg e (s.agree h hh)).le⟩⟩

namespace Schedule

variable {n m : ℕ}

def weaken (s : Schedule R n) (h : n ≤ m) : Schedule R m :=
  {s with bound := fun x => (s.bound x).trans_le h}

theorem changed (s : Schedule R n) {x y : X} (h : x ≤ y) (hn : s.pick x ≠ s.pick y) :
    s.level x < s.level y :=
  lt_of_le_of_ne (s.rise h) (fun he => hn (s.agree h he))

def pull {Y : Type*} [Preorder Y] (s : Schedule R n) (u : Y → X) (hu : Monotone u) :
    Schedule (fun y w => R (u y) w) n :=
  ⟨fun y => s.pick (u y),fun y => s.level (u y),fun y => s.valid (u y),fun y => s.bound (u y),
    s.rise.comp hu,fun _ _ h => s.agree (hu h)⟩

end Schedule

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
