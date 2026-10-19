import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock

/-!
# Common-endpoint connectors for the full-cell Maxwell block

Any common connector from a cell anchor to a translated site changes the
averaged path by a coarse gradient. The energy comparison therefore survives
anchoring at every depth. The connector is explicit data; no regularity or
linearity assumption is needed for this gauge-class identity.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedAnchors
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock MaxwellAveragedBlock

abbrev Connector (n : ℕ) :=
  (Link 4 (doubleIndex n) → ℝ) → Site 4 n → Cell 4 → ℝ

def connectorMean {n : ℕ} (C : Connector n) (A : Link 4 (doubleIndex n) → ℝ) : Site 4 n → ℝ :=
  fun x => (1/16:ℝ) * ∑ ε : Cell 4, C A x ε

/-- The outgoing connector, complete two-link path and reversed connector
at the coarse endpoint, averaged over the same full cell. -/
def block {n : ℕ} (C : Connector n) (A : Link 4 (doubleIndex n) → ℝ) : Link 4 n → ℝ :=
  fun l => (1/16:ℝ) * ∑ ε : Cell 4,
    (C A l.1 ε + A (cellPoint l.1 ε,l.2) + A (cellPoint l.1 ε+step l.2,l.2) -
      C A (l.1+step l.2) ε)

theorem block_eq {n : ℕ} (C : Connector n) (A : Link 4 (doubleIndex n) → ℝ) :
    block C A = MaxwellAveragedBlock.block A + gradient (-connectorMean C A) := by
  funext l
  rcases l with ⟨x,μ⟩
  simp only [block, MaxwellAveragedBlock.block, connectorMean,gradient,Pi.add_apply,Pi.neg_apply,
    sum_add_distrib,sum_sub_distrib]
  ring

lemma gradient_add {n : ℕ} (φ ψ : Site 4 n → ℝ) :
    gradient (φ+ψ) = gradient φ + gradient ψ := by
  funext l
  simp only [gradient,Pi.add_apply]
  ring

lemma block_add {n : ℕ} (A B : Link 4 (doubleIndex n) → ℝ) :
    MaxwellAveragedBlock.block (A+B) = MaxwellAveragedBlock.block A + MaxwellAveragedBlock.block B := by
  funext l
  simp only [MaxwellAveragedBlock.block,Pi.add_apply]
  have he (ε : Cell 4) :
      A (cellPoint l.1 ε,l.2) + B (cellPoint l.1 ε,l.2) +
        (A (cellPoint l.1 ε+step l.2,l.2)+B (cellPoint l.1 ε+step l.2,l.2)) =
      (A (cellPoint l.1 ε,l.2)+A (cellPoint l.1 ε+step l.2,l.2)) +
        (B (cellPoint l.1 ε,l.2)+B (cellPoint l.1 ε+step l.2,l.2)) := by ring
  simp_rw [he,sum_add_distrib]
  ring

lemma iterate_add_gradient (n : ℕ) : ∀ j (A : Link 4 (scaleIndex n j) → ℝ)
    (φ : Site 4 (scaleIndex n j) → ℝ),
    MaxwellAveragedBlock.iterate n j (A+gradient φ) =
      MaxwellAveragedBlock.iterate n j A + gradient (iterateSite n j φ) := by
  intro j
  induction j with
  | zero => intro A φ; rfl
  | succ j ih =>
    intro A φ
    dsimp only [scaleIndex] at A φ
    change MaxwellAveragedBlock.iterate n j (MaxwellAveragedBlock.block (A+gradient φ)) = _
    rw [block_add,MaxwellAveragedBlock.block_gradient,ih]
    rfl

theorem energy_block_le {n : ℕ} (C : Connector n) (A : Link 4 (doubleIndex n) → ℝ) :
    energy (block C A) ≤ energy A := by
  rw [block_eq,energy_add_gradient]
  exact MaxwellAveragedBlock.energy_block_le A

def iterate (C : ∀ n, Connector n) (n : ℕ) :
    (j : ℕ) → (Link 4 (scaleIndex n j) → ℝ) → Link 4 n → ℝ
  | 0,A => A
  | j+1,A => iterate C n j (block (C (scaleIndex n j)) A)

theorem energy_iterate_le (C : ∀ n, Connector n) (n : ℕ) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℝ), energy (iterate C n j A) ≤ energy A := by
  intro j
  induction j with
  | zero => intro A; exact le_rfl
  | succ j ih =>
    intro A
    exact (ih _).trans (energy_block_le (C (scaleIndex n j)) A)

/-- Common-endpoint anchoring changes only the coarse gauge class, even if
connector choices depend on the field or the current lattice. -/
theorem iterate_eq_mod_gradient (C : ∀ n, Connector n) (n : ℕ) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℝ), ∃ φ : Site 4 n → ℝ,
      iterate C n j A = MaxwellAveragedBlock.iterate n j A + gradient φ := by
  intro j
  induction j with
  | zero =>
    intro A
    refine ⟨0,?_⟩
    funext l
    change A l = A l + (0-0)
    ring
  | succ j ih =>
    intro A
    dsimp only [scaleIndex] at A
    obtain ⟨φ,hφ⟩ := ih (block (C (scaleIndex n j)) A)
    refine ⟨iterateSite n j (-connectorMean (C (scaleIndex n j)) A)+φ,?_⟩
    change iterate C n j (block (C (scaleIndex n j)) A) = _
    rw [hφ,block_eq,iterate_add_gradient,gradient_add]
    change _ = (MaxwellAveragedBlock.iterate n j (MaxwellAveragedBlock.block A)) + _
    abel

theorem exists_lift (C : ∀ n, Connector n) (n j : ℕ) (B : Link 4 n → ℝ) :
    ∃ A : Link 4 (scaleIndex n j) → ℝ, ∃ φ : Site 4 n → ℝ,
      iterate C n j A = B+gradient φ := by
  obtain ⟨φ,hφ⟩ := iterate_eq_mod_gradient C n j (iterateLift n j B)
  exact ⟨iterateLift n j B,φ,by simpa only [iterate_iterateLift] using hφ⟩

def generatedEnergy (C : ∀ n, Connector n) (n j : ℕ) (B : Link 4 n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ A : Link 4 (scaleIndex n j) → ℝ, ∃ φ : Site 4 n → ℝ,
    iterate C n j A = B+gradient φ ∧ r=energy A}

/-- The coefficient one survives any common-endpoint connectors, with
nonempty fibers and all volumes and depths quantified after the coefficient. -/
theorem energy_le_generatedEnergy (C : ∀ n, Connector n) (n j : ℕ) (B : Link 4 n → ℝ) :
    energy B ≤ generatedEnergy C n j B := by
  apply le_csInf
  · obtain ⟨A,φ,hA⟩ := exists_lift C n j B
    exact ⟨energy A,A,φ,hA,rfl⟩
  · rintro r ⟨A,φ,hA,rfl⟩
    have h := energy_iterate_le C n j A
    rw [hA,energy_add_gradient] at h
    exact h

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedAnchors
