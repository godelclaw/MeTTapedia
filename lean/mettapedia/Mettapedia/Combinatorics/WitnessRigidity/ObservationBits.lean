import Mettapedia.Combinatorics.WitnessRigidity.ObservationEquations

/-!
# Boolean observations and extension to the cube

Polynomial interpolation on a collection of Boolean patterns has
exactly the same degree as extension to a polynomial on the whole
cube. Multiple states may have the same pattern.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {p : X → Finset ι} {f : X → K} {d k r : ℕ}

def bits (K : Type*) [Field K] (p : X → Finset ι) :=
  Set.range (fun i (x : X) => bit K i (p x))

omit [Fintype ι] in
theorem read_bit (K : Type*) [Field K] (p : X → Finset ι) (i : ι) :
    (fun x => bit K i (p x)) ∈ power (bits K p) 1 :=
  observe (show _ ∈ bits K p from ⟨i,rfl⟩)

omit [Fintype ι] in
theorem read_monomial (K : Type*) [Field K] (p : X → Finset ι) (T : Finset ι) :
    (fun x => monomial K T (p x)) ∈ power (bits K p) T.card := by
  have b := product T (fun i x => bit K i (p x)) (fun _ => 1) (fun i _ => read_bit K p i)
  simpa [monomial_eq] using b

theorem read_polynomial {g : Finset ι → K} (p : X → Finset ι) (h : DegreeLE g d) :
    (fun x => g (p x)) ∈ power (bits K p) d :=
  h.test p (power_law _ _) fun T ht => power_mono ht (read_monomial K p T)

theorem power_bits :
    f ∈ power (bits K p) d ↔ ∃ g : Finset ι → K, Cost g d ∧ ∀ x, f x = g (p x) := by
  constructor
  · intro h
    let P := fun t : X → K => ∃ g : Finset ι → K, Cost g d ∧ ∀ x, t x = g (p x)
    have l : LinearLaw P := by
      constructor
      · exact ⟨_,(Cost.constant 0).mono (Nat.zero_le d),fun _ => rfl⟩
      · rintro a b ⟨u,hu,ea⟩ ⟨v,hv,eb⟩
        exact ⟨_,hu.add hv,fun x => congrArg₂ (· + ·) (ea x) (eb x)⟩
      rintro c a ⟨u,hu,ea⟩
      exact ⟨_,((Cost.constant c).mul hu).mono (by omega),fun x => congrArg (c * ·) (ea x)⟩
    refine power_induction (P := P) l ?_ h
    intro n hn u hu
    choose i hi using hu
    have q := Cost.prod univ (g := fun j => bit K (i j)) (c := fun _ => 1)
      (fun j _ => (LinearForm.bit _ _).cost)
    refine ⟨_,q.mono (by simpa using hn),?_⟩
    intro x
    exact prod_congr rfl fun j _ => (congrFun (hi j) x).symm
  rintro ⟨g,hg,e⟩
  rw [funext e]
  exact read_polynomial p hg.degree

theorem power_id {g : Finset ι → K} :
    g ∈ power (bits K id) d ↔ DegreeLE g d := by
  rw [power_bits]
  exact ⟨fun ⟨u,h,e⟩ => (show g = u from funext e).symm ▸ h.degree,
    fun h => ⟨_,h.cost,fun _ => rfl⟩⟩

theorem lower_of_vanishing {μ : Finset ι → K} (h : Vanishes μ d)
    (read : f ∈ power (bits K p) k) (e : ∀ s, μ s ≠ 0 → ∃ x, p x = s)
    (z : ∀ x, f x ≠ 0 ↔ p x = ∅) (nz : μ ∅ ≠ 0) : d ≤ k := by
  by_contra! hlt
  obtain ⟨g,hg,u⟩ := power_bits.mp read
  have b := hg _ _ h ∅ (by simp; omega)
  have v {s} (a : μ s ≠ 0) : g s ≠ 0 ↔ s = ∅ := by
    obtain ⟨x,rfl⟩ := e _ a
    rw [← u]
    exact z x
  have total : ∑ s, μ s * g s = 0 := by simpa [face] using b
  rw [sum_eq_single ∅] at total
  · exact mul_ne_zero nz ((v nz).mpr rfl) total
  · intro s _ ne
    by_cases hn : μ s = 0
    · rw [hn,zero_mul]
    rw [not_ne_iff.mp (mt (v hn).mp ne),mul_zero]
  · simp

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
