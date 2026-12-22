import Mettapedia.Combinatorics.WitnessRigidity.ChoiceForest
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Independent obligations

A violation in one coordinate is forbidden with *any* other entries.
Under this hypothesis even joint linear maps cannot beat independent
optimal maps on the full product population.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule
variable {F I : Type*} {V X Y : I → Type*} [Field F]
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {D : ∀ i, Set (V i)} {K : Submodule F (∀ i, V i)}

def independent (D : ∀ i, Set (V i)) : Set (∀ i, V i) := {v | ∃ i, v i ∈ D i}

def marginal (K : Submodule F (∀ i, V i)) (i : I) := K.map (LinearMap.proj i)

def box (L : ∀ i, Submodule F (V i)) := Submodule.pi Set.univ L

theorem mem_box {L : ∀ i, Submodule F (V i)} {v : ∀ i, V i} :
    v ∈ box L ↔ ∀ i, v i ∈ L i := by simp [box,Submodule.mem_pi]

theorem le_box {L : ∀ i, Submodule F (V i)} :
    K ≤ box L ↔ ∀ i, marginal K i ≤ L i := by
  constructor
  · rintro h i _ ⟨v,hv,rfl⟩
    exact mem_box.mp (h hv) i
  · intro h v hv
    exact mem_box.mpr fun i => h i ⟨v,hv,rfl⟩

theorem marginal_box (L : ∀ i, Submodule F (V i)) (i : I) :
    marginal (box L) i = L i := by
  classical
  refine le_antisymm (le_box.mp le_rfl i) ?_
  intro x hx
  refine ⟨Pi.single i x,mem_box.mpr fun j => ?_,by simp⟩
  by_cases e : j = i
  · subst j; simpa
  · simp [Pi.single_eq_of_ne e]

theorem safe_pi : Safe (independent D) K ↔ ∀ i, Safe (D i) (marginal K i) := by
  constructor
  · rintro h i _ d ⟨v,hv,rfl⟩
    exact h v ⟨i,d⟩ hv
  · rintro h v ⟨i,d⟩ m
    exact h i _ d ⟨_,m,rfl⟩

theorem safe_box {L : ∀ i, Submodule F (V i)} :
    Safe (independent D) (box L) ↔ ∀ i, Safe (D i) (L i) := by
  simp only [safe_pi,marginal_box]

theorem maximal_pi :
    Maximal (Safe (independent D)) K ↔
      K = box (marginal K) ∧ ∀ i, Maximal (Safe (D i)) (marginal K i) := by
  classical
  constructor
  · intro h
    have s := safe_pi.mp h.1
    refine ⟨le_antisymm (le_box.mpr fun _ => le_rfl)
      (h.2 (safe_box.mpr s) (le_box.mpr fun _ => le_rfl)),fun i => ⟨s i,?_⟩⟩
    intro L good le
    let B := Function.update (marginal K) i L
    have g : Safe (independent D) (box B) := by
      refine safe_box.mpr fun j => ?_
      by_cases e : j = i
      · subst j; simpa [B]
      · simpa [B,e] using s j
    have l : K ≤ box B := by
      refine le_box.mpr fun j => ?_
      by_cases e : j = i
      · subst j; simpa [B]
      · simp [B,e]
    have t : marginal (box B) i ≤ marginal K i := Submodule.map_mono (h.2 g l)
    simpa [marginal_box,B] using t
  · rintro ⟨eq,h⟩
    refine ⟨safe_pi.mpr fun i => (h i).1,fun M s l => ?_⟩
    exact (le_box.mpr fun i => (h i).2 (safe_pi.mp s i) (Submodule.map_mono l)).trans_eq eq.symm

variable [Fintype I] [∀ i, Finite (X i)]

theorem count_pi (f : ∀ i, X i → Y i) :
    (Set.range (Pi.map f)).ncard = ∏ i, (Set.range (f i)).ncard := by
  classical
  let e : (∀ i, Set.range (f i)) ≃ Set.range (Pi.map f) :=
    { toFun := fun y => ⟨fun i => (y i).val,by
        rw [Set.range_piMap]
        exact fun i _ => (y i).property⟩
      invFun := fun y i => ⟨y.val i,by
        obtain ⟨x,h⟩ := y.property
        exact ⟨x i,congrFun h i⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ := fun i => Fintype.ofFinite (X i)
  simpa only [Fintype.card_pi,Set.fintypeCard_eq_ncard] using Fintype.card_congr e.symm

theorem box_count (L : ∀ i, Submodule F (V i)) (φ : ∀ i, X i → V i) :
    (Set.range (view (box L) (Pi.map φ))).ncard =
      ∏ i, (Set.range (view (L i) (φ i))).ncard := by
  rw [← count_pi (X := X) (fun i => view (L i) (φ i))]
  have e (x y : ∀ i, X i) : view (box L) (Pi.map φ) x = view (box L) (Pi.map φ) y ↔
      Pi.map (fun i => view (L i) (φ i)) x = Pi.map (fun i => view (L i) (φ i)) y := by
    rw [view_eq,mem_box,funext_iff]
    exact forall_congr' fun i => view_eq.symm
  exact le_antisymm (range_mono fun x y => (e x y).mpr) (range_mono fun x y => (e x y).mp)

theorem direct_product {n : I → ℕ} (φ : ∀ i, X i → V i)
    (test : ∀ i (L : Submodule F (V i)), Safe (D i) L →
      n i ≤ (Set.range (view L (φ i))).ncard)
    (s : Safe (independent D) K) :
    (∏ i, n i) ≤ (Set.range (view K (Pi.map φ))).ncard := by
  have t := view_anti (Pi.map φ) ((le_box (K := K) (L := marginal K)).mpr fun _ => le_rfl)
  rw [box_count] at t
  exact (Finset.prod_le_prod' fun i _ => test i _ (safe_pi.mp s i)).trans t

end Mettapedia.Combinatorics.WitnessRigidity.Choice
