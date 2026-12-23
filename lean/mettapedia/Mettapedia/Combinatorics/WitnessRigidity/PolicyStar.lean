import Mettapedia.Combinatorics.WitnessRigidity.PolicySimulation

/-!
# Price and outcome must be kept together

An action produces an arbitrary hidden outcome. All outcomes give
the same report. Permuting prices preserves every price-only test.
If a test can condition its price limit on the outcome, transfer is
instead pointwise comparison of all prices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Star

variable {I V : Type*} {n : ℕ}

def monitor (f : Option I → V) : Monitor (Option I) Unit Unit V where
  view := f
  step x _ _ y := x = none ∧ y ≠ none

theorem at_one [Preorder V] (f g : Option I → V) :
    Monitor.bounds (monitor f) {none} (monitor g) {none} (n+1) ↔
      g none ≤ f none ∧ ∀ i, ∃ j, g (some i) ≤ f (some j) := by
  constructor
  · intro sim
    obtain ⟨x,hx,le⟩ := (sim [] (Nat.zero_le _) trivial).1 none rfl
    change x = none at hx
    subst x
    refine ⟨le,fun i => ?_⟩
    have legal : (monitor f).audit.legal {none} [((),())] :=
      ⟨fun _ h => ⟨(),some i,h,by simp⟩,trivial⟩
    obtain ⟨y,hy,bound⟩ := (sim _ (by simp) legal).1 (some i)
      ⟨none,rfl,rfl,by simp⟩
    obtain ⟨z,_,_,ne⟩ := hy
    cases y with
    | none => exact (ne rfl).elim
    | some j => exact ⟨j,bound⟩
  · rintro ⟨base,all⟩
    let R (x y : Option I) := (x = none ↔ y = none) ∧ g y ≤ f x
    apply Monitor.local_bound (R := R)
    · rintro y (rfl : y = none)
      exact ⟨none,rfl,Iff.rfl,base⟩
    · exact fun h => h.2
    · rintro x y h a ⟨o,u,hx,hu⟩
      exact ⟨o,u,h.1.mp hx,hu⟩
    rintro x y h a o (_|i) _ ⟨hy,ne⟩
    · exact (ne rfl).elim
    obtain ⟨j,le⟩ := all i
    exact ⟨some j,⟨h.1.mpr hy,by simp⟩,by simp,le⟩

def scalar (f : I → ℕ) (i : Option I) := i.elim 0 f

def joint (f : I → ℕ) (i : Option I) : Receipt (Option I) ℕ :=
  ⟨i,scalar f i⟩

theorem permute (f : I → ℕ) (e : I ≃ I) (n : ℕ) :
    Monitor.bounds (monitor (scalar f)) {none}
      (monitor (scalar (f ∘ e))) {none} (n+1) :=
  (at_one ..).mpr ⟨le_rfl,fun i => ⟨e i,le_rfl⟩⟩

theorem joint_iff (f g : I → ℕ) :
    Monitor.bounds (monitor (joint f)) {none} (monitor (joint g)) {none} (n+1) ↔
      ∀ i, g i ≤ f i := by
  rw [at_one]
  constructor
  · rintro ⟨_,all⟩ i
    obtain ⟨j,le⟩ := all i
    have eq : i = j := Option.some.inj le.1
    subst j
    exact le.2
  exact fun h => ⟨⟨rfl,le_rfl⟩,fun i => ⟨i,rfl,h i⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Star
