import Mettapedia.Combinatorics.WitnessRigidity.PolicyMonitor

/-!
# Local sufficient conditions for policy transfer

The target must offer every enabled source action. Every possible
response on the target side must be matched on the source side with
the very same action and report. This is a contravariant condition on
choices and a covariant condition on the adverse outcomes they admit.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy

variable {X Y A O W V : Type*} {n : ℕ}

structure Simulation (M : System X A O W) (N : System Y A O W) (R : X → Y → Prop) : Prop where
  answer : ∀ {x y}, R x y → ∀ w, M.accept x w → N.accept y w
  enabled : ∀ {x y}, R x y → ∀ a, M.enabled x a → N.enabled y a
  reply : ∀ {x y}, R x y → ∀ {a o v}, M.enabled x a → N.step y a o v →
    ∃ u, M.step x a o u ∧ R u v

variable {M : System X A O W} {N : System Y A O W} {R : X → Y → Prop}
    {s : Set X} {t : Set Y}

theorem Simulation.safe (sim : Simulation M N R) {x y} (r : R x y) (q : Plan A O W n) :
    M.safe q x → N.safe q y := by
  induction q generalizing x y with
  | finish w => exact sim.answer r w
  | move a c ih =>
    rw [System.safe,System.safe]
    rintro ⟨live,ok⟩
    refine ⟨sim.enabled r a live,fun o v step => ?_⟩
    obtain ⟨u,h,same⟩ := sim.reply r live step
    exact ih o same (ok o u h)

theorem Simulation.transfer (sim : Simulation M N R)
    (cover : ∀ y ∈ t, ∃ x ∈ s, R x y) : transfer M s N t n := by
  intro q ok y hy
  obtain ⟨x,hx,r⟩ := cover y hy
  exact sim.safe r q (ok x hx)

namespace Monitor

variable [Preorder V] {P : Monitor X A O V} {Q : Monitor Y A O V}

theorem local_bound
    (cover : ∀ y ∈ t, ∃ x ∈ s, R x y)
    (view : ∀ {x y}, R x y → Q.view y ≤ P.view x)
    (enabled : ∀ {x y}, R x y → ∀ a, P.audit.enabled x a → Q.audit.enabled y a)
    (reply : ∀ {x y}, R x y → ∀ {a o v}, P.audit.enabled x a → Q.step y a o v →
      ∃ u, P.step x a o u ∧ R u v) : bounds P s Q t n := by
  apply audit_bounds
  apply Simulation.transfer _ cover
  exact ⟨fun r w => downward_avoid w _ _ (view r),enabled,reply⟩

end Monitor

/-- Only records with the same outcome have comparable prices. -/
structure Receipt (B C : Type*) where
  outcome : B
  cost : C

namespace Receipt

variable {B C : Type*} [Preorder C]

instance : Preorder (Receipt B C) where
  le x y := x.outcome = y.outcome ∧ x.cost ≤ y.cost
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem le_iff {x y : Receipt B C} : x ≤ y ↔ x.outcome = y.outcome ∧ x.cost ≤ y.cost := Iff.rfl

theorem mono_iff {test : W → Receipt B C → Prop} :
    Monitor.downward test ↔ ∀ w b c d, c ≤ d → test w ⟨b,d⟩ → test w ⟨b,c⟩ := by
  refine ⟨fun h w b c d le => h w _ _ ⟨rfl,le⟩,?_⟩
  rintro h w ⟨b,c⟩ ⟨e,d⟩ le
  obtain ⟨eq,lt⟩ := le_iff.mp le
  change b = e at eq
  subst e
  exact h w _ _ _ lt

end Receipt
end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy
