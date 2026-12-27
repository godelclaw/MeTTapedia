import Mettapedia.ProbabilityTheory.GaugeIntegration

/-!
# Straightening a field in a rooted forest

A simultaneous update at all vertices, starting with the identity
gauge, stabilizes after the height of the forest. The resulting free
coordinates are measurable functions of the field. In particular we
can compare sections even when their mobile sites are indexed by
different types.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.GaugeIntegration.Forest

variable {E I J G : Type*} {D : Ends E I} (T : Forest D J) [Group G]

/-- At each step propagate from the parent, with inversion if the
link is directed towards the parent. -/
def climb (x : E → G) : ℕ → I → G
  | 0 => fun _ => 1
  | m + 1 => fun i =>
    let e := T.edge (.inl i)
    site (climb x m) (T.up i) *
      (if D.src e = some i then (x e)⁻¹ else x e)

theorem stable (x : E → G) (m n : ℕ) (i : I) (hm : T.rank i < m) (hn : T.rank i < n) :
    T.climb x m i = T.climb x n i := by
  induction m generalizing n i with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he : site (T.climb x m) (T.up i) = site (T.climb x n) (T.up i) := by
        cases h : T.up i with
        | none => rfl
        | some j =>
          have := T.lower i j h
          exact ih n j (by omega) (by omega)
      simp only [climb,he]

/-- Gauge multiplier on the mobile vertices. -/
def turn (x : E → G) (i : I) : G := T.climb x (T.rank i + 1) i

theorem turn_eq (x : E → G) (i : I) :
    let e := T.edge (.inl i)
    T.turn x i = site (T.turn x) (T.up i) *
      (if D.src e = some i then (x e)⁻¹ else x e) := by
  have he : site (T.climb x (T.rank i)) (T.up i) = site (T.turn x) (T.up i) := by
    cases h : T.up i with
    | none => rfl
    | some j => exact T.stable x _ _ j (T.lower i j h) (Nat.lt_succ_self _)
  exact congrArg (· * _) he

theorem oriented (x : E → G) (i : I) :
    D.act (T.turn x) x (T.edge (.inl i)) = 1 := by
  have ht := T.turn_eq x i
  dsimp only at ht
  unfold Ends.act
  rcases T.sides i with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [hl,hr]
    rw [hl,ite_eq_left rfl] at ht
    simp only [site,ht]
    group
  · have h : T.up i ≠ some i := fun e => (T.lower i i e).false
    rw [hl,hr]
    rw [hl,ite_eq_right h] at ht
    simp only [site,ht]
    group

/-- Free coordinates in this section. -/
def coordinates (x : E → G) (j : J) := D.act (T.turn x) x (T.edge (.inr j))

theorem reconstruct (x : E → G) :
    T.fix (T.coordinates x) = D.act (T.turn x) x := by
  funext e
  obtain ⟨i,rfl⟩ := T.edge.surjective e
  cases i with
  | inl i => rw [fix_marked,oriented]
  | inr j => rw [fix_free]; rfl

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

@[fun_prop] theorem measurable_climb (m : ℕ) :
    Measurable (fun x : E → G => T.climb x m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    refine measurable_pi_lambda _ fun i => ?_
    simp only [climb]
    exact ((measurable_site _).comp ih).mul (by split <;> fun_prop)

@[fun_prop] theorem measurable_turn : Measurable (T.turn (G := G)) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).comp (T.measurable_climb _)

@[fun_prop] theorem measurable_coordinates : Measurable (T.coordinates (G := G)) :=
  measurable_pi_lambda _ fun j => (measurable_pi_apply (T.edge (.inr j))).comp
    (D.measurable_act.comp (T.measurable_turn.prodMk measurable_id))

end Mettapedia.ProbabilityTheory.GaugeIntegration.Forest
