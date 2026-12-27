import Mettapedia.Combinatorics.WitnessRigidity.CommonItemSlice

/-!
# Both cover numbers by fooling inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [Fintype I] [Fintype U]
  {A : J → I → Letter U → Prop} {t : Finset J}

omit [Fintype U] in
/-- No box may contain two of these inputs. -/
theorem fool {R : Input I U → Prop} (h : Covers R univ t A)
    {B : Type*} [Fintype B] (x : B → Input I U) (good : ∀ b, R (x b))
    (cross : ∀ a b, (∀ z, (∀ i, z i = x a i ∨ z i = x b i) → R z) → a = b) :
    Fintype.card B ≤ t.card := by
  choose f mem holds using fun b => (h.right (x b) (live_all _)).mp (good b)
  let g : B → ↥t := fun b => ⟨f b,mem b⟩
  have inj : Function.Injective g := by
    intro a b e
    have d : f a = f b := congrArg Subtype.val e
    apply cross
    intro z mix
    exact splice h (mem a) (holds a) (d.symm ▸ holds b) (live_all z) mix
  simpa using Fintype.card_le_of_injective g inj

theorem hit_lower [Nontrivial I] (h : Covers hit univ t A) : Fintype.card U ≤ t.card := by
  obtain ⟨p,q,ne⟩ := exists_pair_ne I
  let x : U → Input I U := fun b _ c => decide (c = b)
  refine fool h x (fun b => ⟨b,by simp [x]⟩) ?_
  intro a b all
  let z : Input I U := fun i => if i = p then x a i else x b i
  obtain ⟨c,hc⟩ := all z (fun i => by dsimp [z]; split <;> simp)
  have e : c = a := by simpa [z,x] using hc p
  have d : c = b := by simpa [z,x,ne.symm] using hc q
  exact e.symm.trans d

theorem hit_upper : Covers hit (univ : Finset I) (univ : Finset U)
    (fun b _ x => x b = true) := by
  constructor
  intro x _
  simp [hit,On]

theorem miss_lower (h : Covers miss univ t A) :
    Fintype.card I ^ Fintype.card U ≤ t.card := by
  let x : (U → I) → Input I U := fun f i b => decide (i ≠ f b)
  rw [← Fintype.card_fun]
  refine fool h x ?_ ?_
  · rintro f ⟨b,hb⟩
    simpa [x] using hb (f b)
  intro f g all
  funext b
  by_contra ne
  let z : Input I U := fun i => if i = f b then x g i else x f i
  apply all z (fun i => by dsimp [z]; split <;> simp)
  refine ⟨b,fun i => ?_⟩
  by_cases e : i = f b <;> simp [z,x,e,ne]

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
