import Mettapedia.Combinatorics.WitnessRigidity.HolePairs

/-!
# A prescribed odd support as the only nonzero binary kernel point
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

def mask (S : Finset I) : Vec I := fun i => if i ∈ S then 1 else 0

variable {r : ℕ}

theorem odd_mask (m : Fintype.card I = 2*r+1) (S : Finset I) (odd : Odd #S) :
    Reads I r (fun u => u = 0 ∨ u = mask S) := by
  obtain ⟨k,h⟩ := odd
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < #S)
  have a : #(S.erase p) = 2*k := by rw [card_erase_of_mem hp]; omega
  have b : #(Sᶜ) = 2*(r-k) := by rw [card_compl]; omega
  have t := pairs (LinearMap.proj p : Vec I →ₗ[F] F) (fun u e => e p) _ a
  have v := pairs (0 : Vec I →ₗ[F] F) (fun _ _ => Or.inl rfl) _ b
  have u := t.and v
  have l := card_le_univ S
  rw [show k+(r-k) = r by omega] at u
  apply u.change
  intro x bit
  change ((∀ i ∈ S.erase p, x i = x p) ∧ ∀ i ∈ Sᶜ, x i = 0) ↔ x = 0 ∨ x = mask S
  constructor
  · rintro ⟨s,z⟩
    have e (i) : x i = if i ∈ S then x p else 0 := by
      split
      next a =>
        by_cases f : i = p
        · rw [f]
        exact s _ (mem_erase.mpr ⟨f,a⟩)
      next a => exact z i (mem_compl.mpr a)
    rcases bit p with r|r
    · exact Or.inl (funext fun i => by simp [e i,r])
    exact Or.inr (funext fun i => by rw [e i,r]; rfl)
  rintro (rfl|rfl)
  · simp
  exact ⟨fun i a => by simp [mask,(mem_erase.mp a).2,hp],
    fun i a => by simp [mask,mem_compl.mp a]⟩

def changes (x y : Cube I) := univ.filter (fun i => x i ≠ y i)

def orient (x : Cube I) : Vec I →ₗ[F] Vec I :=
  LinearMap.pi (fun i => sign x i • (LinearMap.proj i : Vec I →ₗ[F] F))

theorem orient_mask (x y : Cube I) :
    orient x (sign y - sign x) = mask (changes x y) := by
  funext i
  change sign x i * (sign y i - sign x i) = _
  cases a : x i <;> cases b : y i <;> simp [sign,mask,changes,a,b] <;> decide

omit [Fintype I] in
theorem mask_binary (S : Finset I) : Binary (mask S) := by
  intro i
  simp only [BitValue,mask]
  split <;> simp

theorem mask_eq {x y z : Cube I} (e : mask (changes x y) = mask (changes x z)) :
    y = z := by
  funext i
  have t := congrFun e i
  cases a : x i <;> cases b : y i <;> cases c : z i <;>
    simp [mask,changes,a,b,c] at t ⊢

end Mettapedia.Combinatorics.WitnessRigidity.Hole
