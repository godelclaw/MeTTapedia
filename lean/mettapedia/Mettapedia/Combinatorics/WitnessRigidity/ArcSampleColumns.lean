import Mettapedia.Combinatorics.WitnessRigidity.GapPromise
import Mettapedia.Combinatorics.WitnessRigidity.IsolationList
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleMasks

/-!
# One column for the allowed inputs and singleton columns for violated arcs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


abbrev Index (G : I → I → Prop) (K : Type*) := Option (Arc G ⊕ K)

def columns (G : I → I → Prop) (F : K → Finset (Bits I)) :
    Index G K → Finset (Bits I)
  | none => insert blank (univ.filter fun y => ¬Allowed G y)
  | some (.inl e) => {endpoints e.val}
  | some (.inr i) => (F i).erase blank

@[simp] theorem blank_column {j : Index G K} : blank ∈ columns G F j ↔ j = none := by
  match j with
  | none => simp [columns]
  | some (.inl e) => simp [columns,Ne.symm (endpoints_ne e)]
  | some (.inr i) => simp [columns]

theorem positive :
    Success (solution G x) (columns G F) none ↔ Allowed G x := by
  rw [shared_success (satisfies _ _) (blank_column.mpr rfl)]
  constructor
  · intro hn
    by_contra he
    obtain ⟨hu,hh⟩ := forbidden he
    exact hn ⟨x,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he⟩),hu,hh⟩
  · rintro hx ⟨y,hy,hne,hr⟩
    exact (mem_filter.mp ((mem_insert.mp hy).resolve_left hne)).2 (allowed_sub hx hr)

theorem sample (e : Arc G) :
    Success (solution G x) (columns G F) (some (.inl e)) ↔ e.val ∈ conflicts G x := by
  rw [← hit_iff]
  constructor
  · rintro ⟨y,⟨hy,hf⟩,_⟩
    rwa [← show y = endpoints e.val from mem_singleton.mp hf]
  · exact fun h => ⟨_,⟨h,mem_singleton_self _⟩,fun _ hy => mem_singleton.mp hy.2⟩

theorem separation (G : I → I → Prop) (F : K → Finset (Bits I)) :
    Separates (fun x => Success (solution G x) (columns G F))
      (fun j => j = none) (Legal G) (Allowed G) := by
  intro x j hj
  refine ⟨fun hx => blank_column.mp ((alone_success (alone hx) _ j).mp hj),?_⟩
  rintro rfl
  exact positive.mp hj

/-- Only the nonblank part of each described set needs auxiliary filters. -/
theorem valid {X : Type*} {R : X → Bits I → Prop} (G : I → I → Prop)
    (hf : Valid (fun x y => R x y ∧ y ≠ blank) F) :
    Valid R (columns G F) := by
  intro x hx
  by_cases hn : ∃ y, R x y ∧ y ≠ blank
  · obtain ⟨i,y,⟨⟨hy,he⟩,hf⟩,hu⟩ := hf x hn
    refine ⟨some (.inr i),y,⟨hy,mem_erase.mpr ⟨he,hf⟩⟩,?_⟩
    rintro z ⟨hz,hb⟩
    obtain ⟨hne,hk⟩ := mem_erase.mp hb
    exact hu _ ⟨⟨hz,hne⟩,hk⟩
  obtain ⟨y,hy⟩ := hx
  have he (z) (hz : R x z) : z = blank := Classical.byContradiction fun h => hn ⟨z,hz,h⟩
  exact ⟨none,blank,⟨he y hy ▸ hy,blank_column.mpr rfl⟩,fun z hz => he z hz.1⟩

theorem supply {X : Type*} [Fintype X] (G : I → I → Prop)
    (R : X → Bits I → Prop) (hx : Fintype.card X ≤ 2^n) :
    ∃ F : Menu (Fintype.card I) n → Finset (Bits I), Valid R (columns G F) := by
  obtain ⟨F,_,hf⟩ := Isolation.universal hx (fun x y => R x y ∧ y ≠ blank)
  exact ⟨F,valid G hf⟩

theorem length [Fintype K] (G : I → I → Prop) :
    Fintype.card (Index G K) = (arcs G).card + Fintype.card K + 1 := by
  simp only [Index,Arc,Fintype.card_option,Fintype.card_sum,Fintype.card_coe]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
