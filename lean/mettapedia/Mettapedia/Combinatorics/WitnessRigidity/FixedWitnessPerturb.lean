import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessInfinite

/-!
# Only changes in four-entry differences affect the cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

variable {q : W → X → ℝ} {η : ℝ}

/-- Compare only four entries where the original and the alternative are
both feasible. Adding arbitrary row or column charges has zero variation. -/
def Variation (R : W → X → Prop) (p q : W → X → ℝ) (w : W) (d : Finset W) (η : ℝ) :=
  ∀ v ∈ d, ∀ x z, R w x → R w z → R v x → R v z →
    gap q w v z - gap q w v x ≤ gap p w v z - gap p w v x + η

theorem Variation.symm (h : Variation R p q w d η) : Variation R q p w d η := by
  intro v hv x z hx hz rx rz
  linarith [h v hv z x hz hx rz rx]

theorem Intersection.perturb (h : Intersection R p w d ε)
    (diff : Variation R p q w d η) : Intersection R q w d (ε + η) := by
  intro b separate
  have one (v) (hv : v ∈ d) : ∃ t : ℝ,
      (∃ z, R w z ∧ (R v z → t + ε < gap p w v z)) ∧
      ∀ x, R w x → R v x → t < gap p w v x → b v < gap q w v x := by
    obtain ⟨z,hz,f⟩ := separate v hv
    by_cases rz : R v z
    · refine ⟨b v + gap p w v z - gap q w v z + η,⟨z,hz,fun _ => by linarith [f rz]⟩,?_⟩
      intro x hx r le
      linarith [diff v hv x z hx hz r rz]
    by_cases overlap : ∃ y, R w y ∧ R v y
    · obtain ⟨y,hy,ry⟩ := overlap
      refine ⟨b v + gap p w v y - gap q w v y + η,⟨z,hz,fun r => (rz r).elim⟩,?_⟩
      intro x hx r le
      linarith [diff v hv x y hx hy r ry]
    exact ⟨0,⟨z,hz,fun r => (rz r).elim⟩,fun x hx r _ => (overlap ⟨x,hx,r⟩).elim⟩
  choose! t good transfer using one
  obtain ⟨x,hx,all⟩ := h t good
  exact ⟨x,hx,fun v hv r => transfer v hv x hx r (all v hv r)⟩

theorem Uniform.perturb (h : Uniform R p w d ε) (fresh : w ∉ d)
    (diff : Variation R p q w d η) : Uniform R q w d (ε + η) :=
  ((h.intersection fresh).perturb diff).uniform

theorem charges (R : W → X → Prop) (p : W → X → ℝ) (u : W → ℝ) (c : X → ℝ) :
    Variation R p (fun v x => p v x + u v + c x) w d 0 := by
  intro v _ x z _ _ _ _
  unfold gap
  linarith

theorem entrywise (bound : ∀ v x, R v x → |q v x - p v x| ≤ η) :
    Variation R p q w d (4*η) := by
  intro v _ x z hx hz rx rz
  unfold gap
  linarith [(abs_le.mp (bound w x hx)).2,(abs_le.mp (bound w z hz)).1,
    (abs_le.mp (bound v x rx)).1,(abs_le.mp (bound v z rz)).2]

theorem penalty_bound [Fintype X] [Nonempty X] (ne : d.Nonempty)
    (diff : Variation (fun _ _ => True) p q w d η) : penalty q w ne ≤ penalty p w ne + η := by
  obtain ⟨x,t⟩ := (penalty_le (p := p) (w := w) ne).mp le_rfl
  refine (penalty_le ne).mpr ⟨x,fun v hv => ?_⟩
  obtain ⟨z,e⟩ := excess_at q w v
  have b := t v hv
  unfold loss at b ⊢
  rw [e]
  linarith [diff v hv x z trivial trivial trivial trivial,gap_le p w v z]

theorem stable [Fintype X] [Nonempty X] (ne : d.Nonempty)
    (bound : ∀ v x, |q v x - p v x| ≤ η) : |penalty q w ne - penalty p w ne| ≤ 4 * η := by
  have h : Variation (fun _ _ => True) p q w d (4*η) := entrywise (fun v x _ => bound v x)
  exact abs_sub_le_iff.mpr ⟨by linarith [penalty_bound ne h],by linarith [penalty_bound ne h.symm]⟩

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
