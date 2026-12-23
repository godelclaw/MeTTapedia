import Mettapedia.Combinatorics.WitnessRigidity.ContingentVisible

/-!
# Deterministic systems and visible control

An observation preserving verification need not predict the report after
a named action. When it does, the same plan succeeds throughout a fibre
whenever it succeeds anywhere in that fibre.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

variable {X A O W : Type*} {n : ℕ}

structure Process (X A O W : Type*) where
  go : X → A → X
  see : X → O
  check : O → W → Prop

namespace Process
variable (P : Process X A O W)

def system : System X A O W where
  accept x w := P.check (P.see x) w
  step x a o y := y = P.go x a ∧ P.see y = o

theorem visible : P.system.Visible P.see :=
  ⟨fun _ _ _ _ h => h.2,fun _ _ e _ => by simp [system,e]⟩

@[simp] theorem finish (x : X) (w : W) :
    P.system.safe (.finish (n := n) w) x ↔ P.check (P.see x) w := by
  rw [System.safe]; rfl

theorem move (x : X) (a : A) (f : O → Plan A O W n) :
    P.system.safe (.move a f) x ↔ P.system.safe (f (P.see (P.go x a))) (P.go x a) := by
  rw [System.safe]
  refine ⟨fun h => h.2 _ _ ⟨rfl,rfl⟩,fun h => ⟨⟨_,_,rfl,rfl⟩,?_⟩⟩
  rintro o y ⟨rfl,rfl⟩
  exact h

theorem next_mem {s : Set X} {x : X} (hx : x ∈ s) (a : A) :
    P.go x a ∈ P.system.post s a (P.see (P.go x a)) := ⟨x,hx,rfl,rfl⟩

/-- Each named action respects the observation kernel. -/
def Predicts := ∀ ⦃x y⦄, P.see x = P.see y → ∀ a, P.see (P.go x a) = P.see (P.go y a)

/-- Forget the name of the action. This permits matching a move by
a different move. -/
def Matches := ∀ ⦃x y⦄, P.see x = P.see y → ∀ a, ∃ b, P.see (P.go x a) = P.see (P.go y b)

variable {P}

theorem Predicts.matches (h : P.Predicts) : P.Matches := fun _ _ e a => ⟨a,h e a⟩

theorem Predicts.transfer (h : P.Predicts) {x y : X} (e : P.see x = P.see y)
    (p : Plan A O W n) : P.system.safe p x ↔ P.system.safe p y := by
  induction p generalizing x y with
  | finish w => simp [e]
  | move a next ih =>
    rw [P.move,P.move,h e a]
    exact ih _ (h e a)

theorem Predicts.uniform_plan (h : P.Predicts) {s : Set X} (hs : System.uniform P.see s)
    {x : X} (hx : x ∈ s) : P.system.wins s n ↔ P.system.wins {x} n := by
  constructor
  · exact P.system.wins_down (Set.singleton_subset_iff.mpr hx)
  · rintro ⟨p,hp⟩
    exact ⟨p,fun y hy => (h.transfer (hs _ hx _ hy) p).mp (hp _ rfl)⟩

/-- Unnamed matching transfers individual attainability. The action
itself and all later choices are allowed to change in the transport. -/
theorem Matches.individual (h : P.Matches) {x y : X} (e : P.see x = P.see y)
    (p : Plan A O W n) (hp : P.system.safe p x) : ∃ q : Plan A O W n, P.system.safe q y := by
  induction p generalizing x y with
  | finish w => exact ⟨.finish w,by simpa [e] using hp⟩
  | move a f ih =>
    obtain ⟨b,eb⟩ := h e a
    obtain ⟨q,hq⟩ := ih _ eb ((P.move ..).mp hp)
    exact ⟨.move b (fun _ => q),(P.move ..).mpr hq⟩

end Process
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
