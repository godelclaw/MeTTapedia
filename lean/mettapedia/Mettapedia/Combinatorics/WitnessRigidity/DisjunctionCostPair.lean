import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostRise

/-!
# Independent disjunction and additive essential width
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

/-- No monotonicity of the output is assumed. The least observation
must be rejected. -/
structure Pointed (X : Type*) extends Block X where
  size : raw.card ≤ width
  lo : X
  bottom : ∀ x, Seen raw lo x
  zero : out lo = false

def Pointed.fromFull (A : Full X) : Pointed X :=
  ⟨A.toBlock,A.size,A.lo,A.bottom,A.zero⟩

variable (A : Pointed X) (B : Pointed Y)

def joint := (A.raw.image fun p z => p (z : X × Y).1) ∪
  (B.raw.image fun p z => p (z : X × Y).2)

def either (z : X × Y) := A.out z.1 || B.out z.2

theorem axisL : Axis (joint A B) A.raw (fun x => (x,B.lo)) Prod.fst := by
  intro w hw hv
  simp only [joint,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · exact ⟨hp,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim

theorem axisR (x : X) : Axis (joint A B) B.raw (fun y => (x,y)) Prod.snd := by
  intro w hw hv
  simp only [joint,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · exact ⟨hq,rfl⟩

theorem restrictL : either A B ∘ (fun x => (x,B.lo)) = A.out := by
  funext x
  simp [either,B.zero]

theorem restrictR {x : X} (hx : A.out x = false) :
    either A B ∘ (fun y => (x,y)) = B.out := by
  funext y
  simp [either,hx]

theorem needed_union : Essential (joint A B) (either A B) (A.width + B.width) := by
  intro U hu hd
  let L := live (fun x => (x,B.lo)) U
  let R := live (fun y => (A.lo,y)) U
  have hl : A.width ≤ L.card :=
    (axisL A B).lower (B := A.toBlock) (restrictL A B) hu hd
  have hr : B.width ≤ R.card :=
    (axisR A B A.lo).lower (B := B.toBlock) (restrictR A B A.zero) hu hd
  have hd' : Disjoint L R := (axisL A B).disjoint (fun _ _ => rfl) hu
  have he : L ∪ R ⊆ live id U := union_subset (live_sub _ _) (live_sub _ _)
  apply le_trans _ (card_le_card he)
  rw [card_union_of_disjoint hd']
  exact Nat.add_le_add hl hr

theorem least (x : X) (y : Y) : Seen (joint A B) (A.lo,B.lo) (x,y) := by
  intro w hw
  simp only [joint,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · exact A.bottom _ _ hp
  · exact B.bottom _ _ hq

def pair : Pointed (X × Y) where
  raw := joint A B
  out := either A B
  width := A.width + B.width
  needed := needed_union A B
  varies := Varies.of_comp (e := fun x => (x,B.lo)) (by rw [restrictL]; exact A.varies)
  size := (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans A.size) (card_image_le.trans B.size))
  lo := (A.lo,B.lo)
  bottom x := least A B _ _
  zero := by simp [either,A.zero,B.zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
