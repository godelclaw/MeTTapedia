import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetAxis

/-!
# Three independent families of observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {P : Pool X} {Q : Pool Y} {R : Pool Z}

def pack (P : Pool X) (Q : Pool Y) (R : Pool Z) : Pool (X × Y × Z) :=
  ((P.image fun p t => p t.1) ∪ (Q.image fun p t => p t.2.1)) ∪
    (R.image fun p t => p t.2.2)

theorem pack_card (P : Pool X) (Q : Pool Y) (R : Pool Z) :
    (pack P Q R).card ≤ P.card + Q.card + R.card := by
  unfold pack
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)

theorem seen_pack {x x' : X} {y y' : Y} {z z' : Z}
    (hx : Seen P x x') (hy : Seen Q y y') (hz : Seen R z z') :
    Seen (pack P Q R) (x,y,z) (x',y',z') := by
  intro w hw
  simp only [pack,mem_union,mem_image] at hw
  rcases hw with ((⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|⟨r,hr,rfl⟩)
  · exact hx _ hp
  · exact hy _ hq
  · exact hz _ hr

theorem self_seen (P : Pool X) (x : X) : Seen P x x := fun _ _ => le_rfl

theorem axisX (y : Y) (z : Z) :
    Axis (pack P Q R) P (fun x => (x,y,z)) (fun t => t.1) := by
  intro w hw hv
  simp only [pack,mem_union,mem_image] at hw
  rcases hw with ((⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|⟨r,hr,rfl⟩)
  · exact ⟨hp,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim

theorem axisY (x : X) (z : Z) :
    Axis (pack P Q R) Q (fun y => (x,y,z)) (fun t => t.2.1) := by
  intro w hw hv
  simp only [pack,mem_union,mem_image] at hw
  rcases hw with ((⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|⟨r,hr,rfl⟩)
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · exact ⟨hq,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim

theorem axisZ (x : X) (y : Y) :
    Axis (pack P Q R) R (fun z => (x,y,z)) (fun t => t.2.2) := by
  intro w hw hv
  simp only [pack,mem_union,mem_image] at hw
  rcases hw with ((⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|⟨r,hr,rfl⟩)
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · exact ⟨hr,rfl⟩

theorem essential_pack (A : Block X) (B : Block Y) (C : Block Z)
    {f : X × Y × Z → Bool} {x : X} {y : Y} {z z' : Z}
    (hx : f ∘ (fun u => (u,y,z)) = A.out)
    (hy : f ∘ (fun u => (x,u,z')) = B.out)
    (hz : f ∘ (fun u => (x,y,u)) = C.out) :
    Essential (pack A.raw B.raw C.raw) f (A.width + B.width + C.width) := by
  intro U hu hd
  let L := live (fun u => (u,y,z)) U
  let M := live (fun u => (x,u,z')) U
  let N := live (fun u => (x,y,u)) U
  have ha := axisX (P := A.raw) (Q := B.raw) (R := C.raw) y z
  have hb := axisY (P := A.raw) (Q := B.raw) (R := C.raw) x z'
  have hc := axisZ (P := A.raw) (Q := B.raw) (R := C.raw) x y
  have hl : A.width ≤ L.card := ha.lower hx hu hd
  have hm : B.width ≤ M.card := hb.lower hy hu hd
  have hn : C.width ≤ N.card := hc.lower hz hu hd
  have hlm : Disjoint L M := ha.disjoint (fun _ _ => rfl) hu
  have hln : Disjoint L N := ha.disjoint (fun _ _ => rfl) hu
  have hmn : Disjoint M N := hb.disjoint (fun _ _ => rfl) hu
  have he : L ∪ M ∪ N ⊆ live id U :=
    union_subset (union_subset (live_sub _ U) (live_sub _ U)) (live_sub _ U)
  apply le_trans _ (card_le_card he)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hln,hmn⟩),
    card_union_of_disjoint hlm]
  exact Nat.add_le_add (Nat.add_le_add hl hm) hn

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
