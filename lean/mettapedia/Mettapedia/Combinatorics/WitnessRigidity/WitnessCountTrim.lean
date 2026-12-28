import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountSupport

/-!
# Fixing unused witness bits keeps the projected verifier
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {S : Pool X} {V : X × (I → Bool) → Bool}

theorem read_raw {f : (I → Bool) → Bool} : f ∈ (raw I).read ↔ ∃ i, f = wire i := by
  simp only [raw,Bank.rows,Bank.one,List.mem_flatMap,List.mem_map,List.mem_singleton,
    Finset.mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨i,g,rfl,rfl⟩
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,id,rfl,rfl⟩

def expand (R : Finset I) (z : X × (↥R → Bool)) : X × (I → Bool) :=
  (z.1,fun i => if h : i ∈ R then z.2 ⟨i,h⟩ else false)

theorem projection (R : Finset I) (S : Pool X) :
    Projects (ports S (raw I)) (ports S (raw ↥R)) (expand R) := by
  intro f hf
  rcases mem_union.mp hf with h|h
  · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (ports_left _ hg)
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h
  obtain ⟨i,rfl⟩ := read_raw.mp (List.mem_toFinset.mp hg)
  by_cases h : i ∈ R
  · have hh : (wire i ∘ Prod.snd) ∘ expand (X := X) R =
        wire (⟨i,h⟩ : ↥R) ∘ Prod.snd := by funext z; simp [wire,expand,h]
    rw [hh]
    exact mem_union_left _ (ports_right S (read_raw.mpr ⟨_,rfl⟩))
  apply mem_union_right
  have hh : (wire i ∘ Prod.snd) ∘ expand (X := X) R = fun _ => false := by
    funext z; simp [wire,expand,h]
  rw [hh]
  simp [constants]

theorem trim (x₀ : X) (hv : Full (ports S (raw I)) V t) :
    ∃ R : Finset I, R.card ≤ t+1 ∧ Size (ports S (raw ↥R)) (V ∘ expand R) (5*t) ∧
      ∀ x w, V (x,w) = V (expand R (x,fun i => w i.val)) := by
  obtain ⟨U,hu,hc,hd⟩ := hv.cone
  let f (i : I) := wire i ∘ (Prod.snd : X × (I → Bool) → (I → Bool))
  let R := univ.filter fun i => f i ∈ U
  have hi : Function.Injective f := by
    intro i j he
    exact wire_inj (funext fun w => congrFun he (x₀,w))
  have hr : R.image f ⊆ U := by
    intro g hg
    obtain ⟨i,h,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp h).2
  refine ⟨R,?_,hv.size.map (projection _ _),?_⟩
  · rw [← card_image_of_injective R hi]
    exact (card_le_card hr).trans hc
  intro x w
  apply hd
  intro g hg
  rcases mem_union.mp (hu hg) with h|h
  · obtain ⟨v,_,rfl⟩ := mem_image.mp h
    rfl
  obtain ⟨v,hm,rfl⟩ := mem_image.mp h
  obtain ⟨i,rfl⟩ := read_raw.mp (List.mem_toFinset.mp hm)
  have he : i ∈ R := mem_filter.mpr ⟨mem_univ _,hg⟩
  simp [expand,wire,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
