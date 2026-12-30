import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDichotomy
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFraction

/-!
# A fractional cover of a directed cycle by the paths obtained by deletion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable (C : Cycle R) {j : ↥C.nodes → Y}

theorem Cycle.arrive (x z : ↥C.nodes) : ∃ n : ℕ, (C.step^[n]) x = z := by
  refine C.connected (fun i => ∃ n : ℕ, (C.step^[n]) x = i) ⟨x,0,rfl⟩ ?_ z
  rintro y ⟨n,rfl⟩
  exact ⟨n+1,Function.iterate_succ_apply' C.step n x⟩

def Cycle.distance (z x : ↥C.nodes) : ℕ := Nat.find (C.arrive x z)

theorem Cycle.decrease {z x : ↥C.nodes} (hne : z ≠ x) :
    C.distance z (C.step x) < C.distance z x := by
  have he : (C.step^[C.distance z x]) x = z := Nat.find_spec (C.arrive x z)
  cases h : C.distance z x with
  | zero =>
    rw [h] at he
    exact (hne he.symm).elim
  | succ n =>
    rw [h,Function.iterate_succ_apply] at he
    exact Nat.lt_succ_of_le (Nat.find_min' (C.arrive _ _) he)

theorem Cycle.path_cover :
    Cover (C.track id) (fun _ _ => 0) (C.nodes.card - 1) (fun x => univ.erase x)
      (fun z x => (C.distance z x : ℝ)) := by
  constructor
  · intro x
    simp
  intro x y he hn i hx _
  obtain ⟨a,rfl,rfl⟩ := he.resolve_left hn
  exact sub_neg.mpr (Nat.cast_lt.mpr (C.decrease (mem_erase.mp hx).1))

theorem Cycle.path_rate (p : ↥C.nodes → ↥C.nodes → ℝ)
    {r : ℝ} (hr : Rate (cost (C.track id) p) r) :
    ((C.nodes.card - 1 : ℕ) : ℝ)*r ≤ C.nodes.card := by
  let _ : Nonempty ↥C.nodes := C.alive.to_subtype
  have hz : Normal (fun _ _ : ↥C.nodes => (0 : ℝ)) := fun _ => rfl
  obtain ⟨s,hs⟩ := rate (C.track id) hz
  have hh : r ≤ s := by
    refine root_lower hs.2.2 (zero_le_one.trans hr.1) ?_
    intro n _
    have hl : cost (C.track id) p n ≤ cost (C.track id) (fun _ _ => 0) n :=
      mono fun _ _ he => ⟨he.1,by simp [bill]⟩
    exact (hr.2.1 _).trans (by exact_mod_cast hl)
  have he := C.path_cover.rate hz (by have := C.two;omega) hs
  rw [Fintype.card_coe] at he
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans he
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
