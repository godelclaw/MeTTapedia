import Mettapedia.Combinatorics.WitnessRigidity.ServiceInvariant

/-!
# Choosing a maximum-density family inside a restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {a b u : Finset X} {v : Finset Z} {k l : ℚ}

def localSet (d : X → Y) (s : Z → Y) (v : Finset Z) (u : Finset X) :=
  access d s u ∩ v

def Bound (d : X → Y) (s : Z → Y) (a : Finset X) (v : Finset Z) (k : ℚ) :=
  ∀ u ⊆ a, (u.card : ℚ) ≤ k*(localSet d s v u).card

structure Level (d : X → Y) (s : Z → Y) (a : Finset X) (v : Finset Z)
    (b : Finset X) (l : ℚ) : Prop where
  subset : b ⊆ a
  exists_mem : b.Nonempty
  pos : 0 < l
  bound : Bound d s a v l
  exact_count : (b.card : ℚ) = l*(localSet d s v b).card

theorem Bound.positive (h : Bound d s a v k) (hu : u ⊆ a) (hn : u.Nonempty) :
    (0 : ℚ) < (localSet d s v u).card := by
  have he := h u hu
  by_contra! hz
  have ht := le_antisymm hz (Nat.cast_nonneg _)
  rw [ht,mul_zero] at he
  exact he.not_gt (by exact_mod_cast card_pos.mpr hn)

theorem Bound.level (h : Bound d s a v k) (ha : a.Nonempty) :
    ∃ b l, Level d s a v b l ∧ l ≤ k := by
  let c := a.powerset.filter Finset.Nonempty
  have hc : a ∈ c := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩
  let r (t : Finset X) := (t.card : ℚ)/(localSet d s v t).card
  obtain ⟨b,hb,hm⟩ := c.exists_max_image r ⟨a,hc⟩
  obtain ⟨hs,hn⟩ := mem_filter.mp hb
  have hu := mem_powerset.mp hs
  have hp := h.positive hu hn
  have hl : 0 < r b := div_pos (by exact_mod_cast card_pos.mpr hn) hp
  refine ⟨b,r b,⟨hu,hn,hl,?_,(div_mul_cancel₀ _ hp.ne').symm⟩,
    (div_le_iff₀ hp).mpr (h b hu)⟩
  intro u hs
  rcases u.eq_empty_or_nonempty with h₀|ht
  · rw [h₀,card_empty,Nat.cast_zero]
    exact mul_nonneg hl.le (Nat.cast_nonneg _)
  exact (div_le_iff₀ (h.positive hs ht)).mp
    (hm u (mem_filter.mpr ⟨mem_powerset.mpr hs,ht⟩))

theorem Level.residual (h : Level d s a v b l) :
    Bound d s (a \ b) (v \ localSet d s v b) l := by
  intro u hu
  have hs : u ⊆ a := hu.trans sdiff_subset
  have hd : Disjoint u b := Disjoint.mono_left hu sdiff_disjoint
  have he := h.bound _ (union_subset hs h.subset)
  have hc : localSet d s v (u ∪ b) =
      localSet d s (v \ localSet d s v b) u ∪ localSet d s v b := by
    ext z
    simp only [localSet,join_access,mem_sdiff,mem_inter,mem_union]
    tauto
  have hd' : Disjoint (localSet d s (v \ localSet d s v b) u) (localSet d s v b) :=
    disjoint_left.mpr fun _ hz ht => (mem_sdiff.mp (mem_inter.mp hz).2).2 ht
  rw [card_union_of_disjoint hd,hc,card_union_of_disjoint hd',Nat.cast_add,Nat.cast_add,
    mul_add,← h.exact_count] at he
  exact le_of_add_le_add_right he

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
