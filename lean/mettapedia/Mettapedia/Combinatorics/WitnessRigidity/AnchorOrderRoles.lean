import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderGreedy

/-!
# Three roles permitting any pairing with equal point labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

abbrev Slot (r : I → Option Bool) (b : Option Bool) := {i : I // r i = b}

def Tagged (r : I → Option Bool) (f : P → H) (x : I → H × P) :=
  (∀ i : Slot r none, (x i).1 = f (x i).2) ∧
  (∀ i : Slot r (some false), ∀ j : Slot r (some true),
    (x i).2 = (x j).2 → (x i).1 ≠ (x j).1) ∧
  ∃ e : Slot r (some false) ≃ Slot r (some true),
    ∀ i : Slot r (some false), (x i).2 = (x (e i)).2

variable [Fintype I]

theorem match_slots (r : I → Option Bool) (v : I → P)
    (h : ∀ p, (univ.filter fun i => r i = some false ∧ v i = p).card =
      (univ.filter fun i => r i = some true ∧ v i = p).card) :
    ∃ e : Slot r (some false) ≃ Slot r (some true),
      ∀ i : Slot r (some false), v i = v (e i) := by
  let w (b : Bool) (i : Slot r (some b)) := v i
  have hc (b : Bool) (p : P) :
      Fintype.card {i // w b i = p} =
        (univ.filter fun i => r i = some b ∧ v i = p).card :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun i => r i = some b) (fun i => v i = p))).trans (Fintype.card_subtype _)
  let e (p) := Fintype.equivOfCardEq ((hc false p).trans ((h p).trans (hc true p).symm))
  exact ⟨Equiv.ofFiberEquiv (f := w false) (g := w true) e,fun i =>
    (Equiv.ofFiberEquiv_map (f := w false) (g := w true) e i).symm⟩

theorem tagged [Nonempty H] (x : I → H × P) : ∃ r f, Tagged r f x := by
  let T (p : P) := univ.filter (fun i => (x i).2 = p)
  have ht (i : I) (p : P) : i ∈ T p ↔ (x i).2 = p := by simp [T]
  choose s u f hs hu hw hf he using fun p => balance (fun i => (x i).1) (T p)
  let r (i : I) : Option Bool :=
    if i ∈ s (x i).2 then some false else if i ∈ u (x i).2 then none else some true
  refine ⟨r,f,?_,?_,match_slots r (fun i => (x i).2) ?_⟩
  · rintro ⟨i,hi⟩
    unfold r at hi
    split_ifs at hi with ha hb
    exact hf _ _ hb
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ (hp : (x i).2 = (x j).2) hg
    unfold r at hi hj
    rw [hp] at hi
    have ha : i ∈ s (x j).2 := by simpa using hi
    have hb := hw _ _ ha j ((ht _ _).mpr rfl) hg
    simp [hb] at hj
  intro p
  have hl : (univ.filter fun i => r i = some false ∧ (x i).2 = p) = s p := by
    ext i
    by_cases h : (x i).2 = p
    · simp [r,h]
    have hn : i ∉ s p := fun ha => h ((ht i p).mp (hs _ ha))
    simp [h,hn]
  have hr : (univ.filter fun i => r i = some true ∧ (x i).2 = p) = (T p \ s p) \ u p := by
    ext i
    by_cases h : (x i).2 = p
    · by_cases hs' : i ∈ s p <;> simp [r,h,ht,hs']
    simp [h,ht]
  rw [hl,hr,he]

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
