import Mettapedia.Combinatorics.WitnessRigidity.ServiceLimit

/-!
# Strict improvement and the induced offer relation of a matching problem
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

def offers (R : X → Z → Prop) (z : Z) := univ.filter (fun x => R x z)

omit [Fintype Z] in
theorem offered {x : X} {z : Z} : ask x ≤ offers R z ↔ R x z := by simp [ask,offers]

def Better (R S : X → Z → Prop) (k : ℚ) :=
  ∃ u, ∀ v, loss ask (offers S) k v < loss ask (offers R) k u

def arrows (P : X → Z → ℚ) (R : X → Z → Prop) := Arrow P ask (offers R)

omit [Fintype Z] in
theorem arrows_iff {a b : Z} :
    arrows P R a b ↔ ∃ x, 0 < P x a ∧ R x b := by simp only [arrows,Arrow,offered]

omit [Fintype Z] in
theorem extends_iff : Extends ask (offers R) ask (offers S) ↔ R ≤ S := by
  simp only [Extends,offered]
  rfl

theorem better_iff (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (he : R ≤ S) (hk : 0 ≤ k) :
    Better R S k ↔ Crosses P ask (offers S) w k := by
  obtain ⟨r',w',h'⟩ := (profile_iff (d := ask) (s := offers S)).mpr (by
    intro x
    obtain ⟨z,hz,_⟩ := h.minimum x
    exact ⟨z,extends_iff.mpr he _ _ hz⟩)
  rw [← h.path ha (extends_iff.mpr he) h' hk]
  constructor
  · rintro ⟨u,hu⟩
    rw [← h'.attains hk]
    exact (hu _).trans_le (h.upper _ _)
  intro hl
  exact ⟨high r k,fun v => (h'.upper k v).trans_lt (hl.trans_eq (h.attains hk).symm)⟩

theorem old_order (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (u v : Z) (he : arrows P R u v) : w u ≤ w v := by
  obtain ⟨x,hx,ht⟩ := he
  exact (ha.active h hx).symm.trans_le (h.order _ _ ht)

theorem old_wait (ha : Allocation ask (offers R) w P) (z) (hz : 0 < w z) :
    arrows P R z z := ha.wait (fun _ _ h => h) hz

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
