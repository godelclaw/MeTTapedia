import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeCorner

/-!
# Distinct witnesses on the boundary of a root-free set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable {i j : I} {x y : Vertex I} {U : Finset (Vertex I)}

def Tag (x : Vertex I) (i : I) (y : Vertex I) :=
  y.val i = true ∧ ∀ j, j ≠ i → y.val j = true → x.val j = true

def Label (x : Vertex I) (i : I) (y : Vertex I) :=
  (x.val i = true ∧ y.val = FairCube.flip i x.val) ∨ (x.val i = false ∧ Tag x i y)

theorem Label.unique (hi : Label x i y) (hj : Label x j y) : i = j := by
  by_contra hn
  rcases hi with ⟨ha,hb⟩|⟨ha,hb,hc⟩ <;> rcases hj with ⟨hd,he⟩|⟨hd,he,hf⟩
  · have hh := congrFun (hb.symm.trans he) i
    simp [flip_at,flip_else hn,ha] at hh
  · simp [hb,flip_else (Ne.symm hn),hd] at he
  · simp [he,flip_else hn,ha] at hb
  · exact Bool.false_ne_true (ha.symm.trans (hf _ hn hb))

variable [Fintype I]

theorem border (hy : y ∉ U) (hx : x ∈ U) (hr : edge y x) : y ∈ boundary edge U := by
  simp only [boundary,mem_filter,mem_univ,true_and]
  exact ⟨hy,x,hx,hr⟩

theorem outside (hu : ∀ i, unit i ∉ U) (hx : x ∈ U) (hi : x.val i = false) :
    ∃ y ∈ boundary edge U, Tag x i y := by
  have hn : FairCube.flip i x.val ≠ blank := by
    intro he
    have hh := congrFun he i
    simp [flip_at,hi,blank] at hh
  let z : Vertex I := ⟨_,hn⟩
  have ht : Tag x i z :=
    ⟨by simp [z,flip_at,hi],fun j hj he => by simpa [z,flip_else hj] using he⟩
  by_cases hz : z ∈ U
  · let V := U.filter (Tag x i)
    obtain ⟨a,ha,hm⟩ := V.exists_min_image (fun w => (active w.val).card)
      ⟨z,mem_filter.mpr ⟨hz,ht⟩⟩
    obtain ⟨hh,h₀,h₁⟩ := mem_filter.mp ha
    have ho (j : I) : a ≠ unit j := by rintro rfl; exact hu j hh
    obtain ⟨j,hj,h₂⟩ := second (ho i) h₀
    obtain ⟨y,he,hedge,hlt⟩ := clear (ho j) h₂
    have hy : Tag x i y := by
      refine ⟨by rw [he,flip_else (Ne.symm hj),h₀],fun l hl h₃ => h₁ _ hl ?_⟩
      by_cases h : l = j
      · rwa [h]
      · simpa [he,flip_else h] using h₃
    have hn' : y ∉ U := fun h => hlt.not_ge (hm _ (mem_filter.mpr ⟨h,hy⟩))
    exact ⟨y,border hn' hh hedge,hy⟩
  · exact ⟨z,border hz hx ⟨i,twice i x.val⟩,ht⟩

theorem fan (I : Type*) [Fintype I] : Fan (unit (I := I)) edge := by
  intro U hn hu
  obtain ⟨x,hx,hm⟩ := U.exists_min_image (fun w => (active w.val).card) hn
  have h (i : I) : ∃ y ∈ boundary edge U, Label x i y := by
    cases hi : x.val i with
    | false =>
      obtain ⟨y,hy,ht⟩ := outside hu hx hi
      exact ⟨y,hy,.inr ⟨hi,ht⟩⟩
    | true =>
      have ho : x ≠ unit i := by rintro rfl; exact hu i hx
      obtain ⟨y,he,hr,hl⟩ := clear ho hi
      have hy : y ∉ U := fun h => hl.not_ge (hm _ h)
      exact ⟨y,border hy hx hr,.inl ⟨hi,he⟩⟩
  choose v hv ht using h
  have hh : Function.Injective v := fun i j he => (ht i).unique (he.symm ▸ ht j)
  rw [← card_univ]
  exact card_le_card_of_injOn v (fun i _ => hv i) hh.injOn

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
