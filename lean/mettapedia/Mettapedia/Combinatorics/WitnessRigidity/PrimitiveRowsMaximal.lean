import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsFixed

/-!
# Maximal replacement by constant relations

Choose a full presentation having as many constant rows as possible.
Its signed maximal minors already have trivial common divisor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

def Primitive {I : Type*} [CommRing R] (p : I → R) :=
  ∀ g, (∀ j, g ∣ p j) → IsUnit g

variable [Field K]

structure Reduction (A : ArrayM r (Poly σ K)) (s : Finset (Fin r))
    (B : ArrayM r (Poly σ K)) : Prop where
  full : Full B
  kills : Kills B (cof A)
  keep : ∀ i ∉ s, B i = A i
  fixed : ∀ i ∈ s, Constant (B i)

variable {A B : ArrayM r (Poly σ K)} {s : Finset (Fin r)}

def Saturated (A : ArrayM r (Poly σ K)) (s : Finset (Fin r))
    (B : ArrayM r (Poly σ K)) :=
  ∀ (v : Row r (Poly σ K)), Constant v → v ⬝ᵥ cof A = 0 →
    ∀ i ∉ s, ¬Full (B.updateRow i v)

theorem Reduction.extend (h : Reduction A s B) {v : Row r (Poly σ K)}
    (con : Constant v) (zero : v ⬝ᵥ cof A = 0) {i : Fin r} (big : Full (B.updateRow i v)) :
    Reduction A (insert i s) (B.updateRow i v) := by
  refine ⟨big,h.kills.update zero i,fun j out => ?_,fun j mem => ?_⟩
  · have ne : j ≠ i := fun e => out (mem_insert.mpr (.inl e))
    rw [updateRow_ne ne]
    exact h.keep j (fun hj => out (mem_insert_of_mem hj))
  · by_cases eq : j = i
    · subst j; rwa [updateRow_self]
    rw [updateRow_ne eq]
    exact h.fixed j ((mem_insert.mp mem).resolve_left eq)

theorem Full.maximal (big : Full A) :
    ∃ (s : Finset (Fin r)), ∃ B, Reduction A s B ∧ Saturated A s B := by
  let choices := univ.filter (fun t => ∃ T, Reduction A t T)
  have init : Reduction A ∅ A := ⟨big,kills_self _,fun _ _ => rfl, by simp⟩
  have ne : choices.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, A, init⟩⟩
  obtain ⟨s,hs,maximal⟩ := exists_max_image choices Finset.card ne
  obtain ⟨B,h⟩ := (mem_filter.mp hs).2
  refine ⟨s,B,h,fun v con zero i out large => ?_⟩
  have le := maximal (insert i s) (mem_filter.mpr ⟨mem_univ _,_,h.extend con zero large⟩)
  rw [card_insert_of_notMem out] at le
  exact Nat.not_succ_le_self _ le

theorem Reduction.moves (h : Reduction A s B) {v : Row r (Poly σ K)} {e : σ}
    (move : Moves A e v) : Moves B e v := by
  intro i
  by_cases mem : i ∈ s
  · exact ⟨0, by rw [zero_smul,add_zero]; exact (h.fixed i mem).fixed e⟩
  obtain ⟨c,hc⟩ := move i
  refine ⟨c,?_⟩
  change suppress e ∘ B i = _
  rw [h.keep i mem]
  exact hc

theorem Saturated.primitive (maximal : Saturated A s B) (h : Reduction A s B)
    (dirs : Directions A) : Primitive (cof B) := by
  intro g div
  by_contra nu
  obtain ⟨j,hj⟩ := h.full
  obtain ⟨e,mem⟩ := uses_variable (ne_zero_of_dvd_ne_zero hj (div j)) nu
  obtain ⟨v,hv,move⟩ := dirs e
  have shift := h.moves move
  have zero := fixed_zero mem (divides_border div v) (shift.invariant hv)
  have stop := maximal v hv (h.full.transfer h.kills zero)
  have fixed := shift.fixed_cof sᶜ
    (fun i hi => h.fixed i (by simpa using hi)) (fun i hi => stop i (mem_compl.mp hi)) j
  exact hj (fixed_zero mem (div j) fixed)

theorem primitive_reduction (big : Full A) (dirs : Directions A) :
    ∃ (s : Finset (Fin r)), ∃ B, Reduction A s B ∧ Saturated A s B ∧ Primitive (cof B) := by
  obtain ⟨s,B,h,sat⟩ := big.maximal
  exact ⟨s,B,h,sat,sat.primitive h dirs⟩

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
