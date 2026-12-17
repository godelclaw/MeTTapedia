import Mettapedia.ProbabilityTheory.WitnessWeightsCounts
import Mettapedia.ProbabilityTheory.WitnessWeightsPrior
import Mettapedia.Combinatorics.WitnessRigidity.ThinError

/-!
# When counting extensions changes a posterior

Read the bits in Y and ignore the rest. This lets a query and a family
of finite extension sets use the ambient indexing of the cube. Positive
odds on ignored bits are arbitrary and have no effect on the answer.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

open Mettapedia.ProbabilityTheory.WitnessWeights
  (World Quiet Profile flipBit Safe safe_iff_quiet ofWitnesses
    conditioned Full bernoulli_iff_split live safe_iff_split)

variable {n : ℕ} {Y B D : Finset (Fin n)} {i : Fin n} {q : Finset (Fin n) → Bool}
  {k : Finset (Fin n) → ℕ} {f : Finset (Fin n) → F} {r j : ℕ}

def view (Y : Finset (Fin n)) (x : World n) := Y.filter (fun i => x i)

theorem view_mem (x : World n) : i ∈ view Y x ↔ i ∈ Y ∧ x i = true := mem_filter

def answer (q : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ := (q x).toNat

def profile (Y : Finset (Fin n)) (q : Finset (Fin n) → Bool) (k : Finset (Fin n) → ℕ) :
    Profile n := ⟨fun x => q (view Y x),fun x => k (view Y x)⟩

/-- Each world is weighted by Bennett's cardinality of its actual extension set. -/
def fromCells (f : Finset (Fin n) → F) (Y : Finset (Fin n)) (q : Finset (Fin n) → Bool) :
    Profile n := ofWitnesses (fun x => q (view Y x)) (fun x => cell f Y (view Y x))

theorem fromCells_eq : fromCells f Y q = profile Y q (counts f Y) := rfl

theorem quiet_iff :
    ¬Quiet (fun x => k (view Y x)) i ↔ i ∈ Y ∧ ∃ y, Changes ∅ Y k i y := by
  constructor
  · intro h
    unfold Quiet at h
    push Not at h
    obtain ⟨x,ne⟩ := h
    have hi : i ∈ Y := by
      by_contra v
      apply ne
      apply congrArg k
      ext j
      by_cases e : j = i
      · subst j; simp [view,v]
      simp only [view_mem,flipBit,Function.update_of_ne e]
    let y := (view Y x).erase i
    refine ⟨hi,y,(erase_subset ..).trans (filter_subset ..),notMem_erase i _,?_⟩
    rw [empty_union,empty_union]
    have flip : view Y (flipBit i x) = if x i then y else insert i y := by
      ext j
      by_cases e : j = i
      · subst j
        cases u : x i <;> simp [y,view,flipBit,u,hi]
      cases u : x i <;> simp [y,view,flipBit,u,e]
    rw [flip] at ne
    cases u : x i with
    | false =>
      have nz : i ∉ view Y x := by simp [view,u]
      simpa only [u,Bool.false_eq_true,ite_false,y,erase_eq_of_notMem nz] using ne
    | true =>
      have z : i ∈ view Y x := by simp [view,u,hi]
      simpa only [u,ite_true,y,insert_erase z] using ne.symm
  rintro ⟨hi,y,sub,ni,c⟩ h
  let x : World n := fun i => decide (i ∈ y)
  have e : view Y x = y := by
    ext j
    simp [view,x]
    exact fun h => sub h
  have b : view Y (flipBit i x) = insert i y := by
    ext j
    by_cases v : j = i
    · subst j; simp [view,x,flipBit,ni,hi]
    simpa only [view_mem,flipBit,Function.update_of_ne v,mem_insert,v,false_or] using
      Finset.ext_iff.mp e j
  have g := h x
  dsimp only at g
  rw [e,b] at g
  exact c (by simpa only [empty_union] using g)

def Preserves (P : Profile n) : Prop :=
  ∀ p, Full p → conditioned P p (live P) = conditioned P p P.m

theorem unsafe_iff (pos : ∀ x ⊆ Y, 0 < k x) :
    ¬Preserves (profile Y q k) ↔ Conflict ∅ Y (answer q) k := by
  let P := profile Y q k
  have t (x : World n) : P.m x ≠ 0 := (pos _ (filter_subset ..)).ne'
  have hv : Mettapedia.ProbabilityTheory.WitnessWeights.Valid P := ⟨fun _ => false,t _⟩
  have e (i : Fin n) : Quiet P.q i ↔ Quiet (fun x => answer q (view Y x)) i := by
    have u : ∀ a b : Bool, a.toNat = b.toNat ↔ a = b := by decide
    simp only [Quiet,P,profile,answer,u]
  rw [Preserves,bernoulli_iff_split hv,← safe_iff_split hv,safe_iff_quiet t]
  change (¬∀ i, Quiet P.q i ∨ Quiet (fun x => k (view Y x)) i) ↔ _
  simp only [e,not_forall,not_or,quiet_iff,Conflict]
  constructor
  · rintro ⟨i,⟨hi,x,a⟩,_,y,b⟩
    exact ⟨i,hi,x,y,a,b⟩
  rintro ⟨i,hi,x,y,a,b⟩
  exact ⟨i,⟨hi,x,a⟩,hi,y,b⟩

/-- All full-support product priors may be replaced by all fair faces. -/
theorem preserves_iff (pos : ∀ x ⊆ Y, 0 < k x) :
    Preserves (profile Y q k) ↔
      ∀ B D, B ∪ D ⊆ Y → Disjoint B D → error B D (answer q) k = 0 := by
  rw [← not_iff_not,unsafe_iff pos,fair_iff]
  push Not
  rfl

theorem cell_conflict (p : Pivot f Y) :
    ¬Preserves (fromCells f Y q) ↔ Conflict ∅ Y (answer q) (counts f Y) := by
  rw [fromCells_eq]
  exact unsafe_iff (k := counts f Y) (fun _ hx => card_pos.mpr (p.nonempty hx))

theorem detected_unsafe {d : ℕ} (p : Pivot f Y)
    (h : Detected (answer q) (counts f Y) Y d) : ¬Preserves (fromCells f Y q) := by
  obtain ⟨B,D,sub,dis,_,e⟩ := h
  exact (cell_conflict p).mpr (fair_iff.mpr ⟨B,D,sub,dis,e⟩)

/-- At any fixed distance below twice minimum only bounded-dimensional
fair faces are needed. The number of fixed bits is unrestricted. -/
theorem stable_iff (p : Pivot f Y) (t : Below (weight f) Y.card r) (large : 2^r ≤ 3^j) :
    ¬Preserves (fromCells f Y q) ↔ Detected (answer q) (counts f Y) Y (2*j*r) :=
  ⟨fun h => stable_test p t large ((cell_conflict p).mp h),detected_unsafe p⟩

theorem endpoint_iff (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card) :
    ¬Preserves (fromCells f Y q) ↔ Detected (answer q) (counts f Y) Y 4 :=
  ⟨fun h => endpoint_test p t ((cell_conflict p).mp h),detected_unsafe p⟩

theorem thin_iff (p : Pivot f Y) (t : Thin f Y) : ¬Preserves (fromCells f Y q) ↔
    ∃ B D, B ∪ D ⊆ Y ∧ Disjoint B D ∧ (D.card = 1 ∨ D.card = 2) ∧
      total B D (counts f Y) = 2^D.card+1 ∧
      (error B D (answer q) (counts f Y)).natAbs = 1 := by
  constructor
  · intro h
    exact thin_error p t (fun z _ => by unfold answer; cases q z <;> decide)
      ((cell_conflict p).mp h)
  rintro ⟨B,D,sub,dis,sz,_,e⟩
  apply detected_unsafe (d := 2) p
  exact ⟨B,D,sub,dis,by omega,by omega⟩

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
