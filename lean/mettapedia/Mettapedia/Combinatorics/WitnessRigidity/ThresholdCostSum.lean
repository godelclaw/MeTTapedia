import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostScale

/-!
# Adding independent scores keeps every cut essential
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable (A : Scale X) (B : Scale Y) {k r t u : ℕ}

def score (p : X × Y) := A.value p.1 + B.value p.2
def signals := (A.raw.image fun p z => p (z : X × Y).1) ∪
  (B.raw.image fun p z => p (z : X × Y).2)

theorem axis₁ (y : Y) : Axis (signals A B) A.raw (fun x => (x,y)) Prod.fst := by
  intro w hw hv
  simp only [signals,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · exact ⟨hp,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim

theorem axis₂ (x : X) : Axis (signals A B) B.raw (fun y => (x,y)) Prod.snd := by
  intro w hw hv
  simp only [signals,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · obtain ⟨_,_,h⟩ := hv; exact (h rfl).elim
  · exact ⟨hq,rfl⟩

theorem sees {x x' : X} {y y' : Y} (hx : Seen A.raw x x') (hy : Seen B.raw y y') :
    Seen (signals A B) (x,y) (x',y') := by
  intro w hw
  simp only [signals,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · exact hx _ hp
  · exact hy _ hq

theorem section₁ (y : Y) :
    atLeast (score A B) t ∘ (fun x => (x,y)) = atLeast A.value (t - B.value y) := by
  funext x
  rw [Bool.eq_iff_iff,Function.comp_apply,atLeast,atLeast,decide_eq_true_eq,decide_eq_true_eq]
  simp only [score]
  omega

theorem section₂ (x : X) :
    atLeast (score A B) t ∘ (fun y => (x,y)) = atLeast B.value (t - A.value x) := by
  funext y
  rw [Bool.eq_iff_iff,Function.comp_apply,atLeast,atLeast,decide_eq_true_eq,decide_eq_true_eq]
  simp only [score]
  omega

theorem balance (ht : 0 < t) (ht' : t ≤ A.cap + B.cap) :
    ∃ x, 0 < t - A.value x ∧ t - A.value x ≤ B.cap := by
  obtain ⟨x,hx⟩ := attained A (t := t - B.cap) (by omega)
  have := B.pos
  exact ⟨x,by omega,by omega⟩

theorem essential_sum (ht : 0 < t) (ht' : t ≤ A.cap + B.cap) :
    Essential (signals A B) (atLeast (score A B) t) (A.width + B.width) := by
  obtain ⟨x,hx,hx'⟩ := balance A B ht ht'
  obtain ⟨y,hy,hy'⟩ := balance B A ht (by omega)
  intro U hu hd
  let L := live (fun x => (x,y)) U
  let R := live (fun y => (x,y)) U
  have hl : A.width ≤ L.card :=
    (axis₁ A B y).lower (B := cut A hy hy') (section₁ A B y) hu hd
  have hr : B.width ≤ R.card :=
    (axis₂ A B x).lower (B := cut B hx hx') (section₂ A B x) hu hd
  have hd' : Disjoint L R := (axis₁ A B y).disjoint (fun _ _ => rfl) hu
  have he : L ∪ R ⊆ live id U := union_subset (live_sub _ _) (live_sub _ _)
  apply le_trans _ (card_le_card he)
  rw [card_union_of_disjoint hd']
  exact Nat.add_le_add hl hr

def combine : Scale (X × Y) where
  raw := signals A B
  value := score A B
  width := A.width + B.width
  cap := A.cap + B.cap
  lo := (A.lo,B.lo)
  hi := (A.hi,B.hi)
  pos := Nat.add_pos_left A.pos _
  bound x := Nat.add_le_add (A.bound _) (B.bound _)
  bottom x := sees _ _ (A.bottom _) (B.bottom _)
  top x := sees _ _ (A.top _) (B.top _)
  zero := by simp [score,A.zero,B.zero]
  full := by simp [score,A.full,B.full]
  size := (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans A.size) (card_image_le.trans B.size))
  needed _ := essential_sum A B
  higher := by
    rintro ⟨x,y⟩ n h h'
    change A.value x + B.value y ≤ n at h
    have := A.bound x
    have := B.bound y
    obtain ⟨x',hx,he⟩ := A.higher x (min A.cap (n - B.value y)) (by omega) (by omega)
    obtain ⟨y',hy,hf⟩ := B.higher y (n - A.value x') (by omega) (by omega)
    exact ⟨(x',y'),sees A B hx hy,show A.value x' + B.value y' = n by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
