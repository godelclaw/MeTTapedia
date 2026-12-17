import MettapediaFourColor.LocalPolarBridgeRank
import MettapediaFourColor.LocalPolarThroat

/-! The first and third moves have support at the north pole, the second at the south -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable (a : n % 12 = 1) (g : 12 ≤ n)

theorem at_cap (n : ℕ) (b : Bool) (x : Option T) :
    Sum.inl (b,x) ∈ throat n b := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem at_front (i : Fin (n + 1)) (h : i.val < 3) (x : Slot) :
    Sum.inr (i,x) ∈ throat n false := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(⟨i.val,h⟩,x),Finset.mem_univ _,pin_val i x.1 x.2⟩)

theorem at_back (i : Fin (n + 1)) (h : i.val = n) (x : Slot) :
    Sum.inr (i,x) ∈ throat n true := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(0,!x.1,-x.2),Finset.mem_univ _,by simp [row,pin,Fin.ext_iff,h]⟩)

def template (a : n % 12 = 1) (b : Bool) (x : V n) :=
  if b then (launch a).tag x else start x

theorem north_only (b : Bool) (x : V n) (h : x ∉ throat n false) :
    (bridge a g b).tag x = template a b x := by
  rcases x with ⟨_|_,t⟩|⟨i,y⟩
  · exact (h (at_cap _ _ _)).elim
  · cases b
    · cases t <;> rfl
    cases t with
    | none => rfl
    | some t => by_cases m : t = 0 <;>
      simp [template,launch,Layout.tag,Layout.atSite,bridge,other,cap,m,march]
  have i0 : 3 ≤ i.val := by by_contra! v; exact h (at_front _ v _)
  have f : (bridge a g b).tag (.inr (i,y)) =
      if b ∧ i.val = n ∧ y = (true,0) then none else some 0 := by
    by_cases q : i.val = 3
    · have u : y ≠ (false,2) := by
        rintro rfl
        apply h
        rw [← pin_val,q]
        exact Finset.mem_insert_self _ _
      rw [front _ _ _ _ _ (by omega)]
      have e : (⟨i.val,by omega⟩ : Fin 4) = 3 := Fin.ext q
      rw [e]
      simp [shortBlock,u,show i.val ≠ n by omega]
    exact far _ _ _ _ _ (by omega)
  rw [f]
  rcases y with ⟨c,j⟩
  cases b <;> cases c <;> by_cases k : j = 0 <;>
    simp [template,launch,read_march,start,k,show i.val ≠ 0 by omega]

theorem south_only (x : V n) (h : x ∉ throat n true) :
    (bridge a g false).tag x = (bridge a g true).tag x := by
  rcases x with ⟨_|_,t⟩|⟨i,y⟩
  · rfl
  · exact (h (at_cap _ _ _)).elim
  have u : i.val ≠ n := fun m => h (at_back _ m _)
  by_cases f : i.val < 4
  · rw [front _ _ _ _ _ f,front _ _ _ _ _ f]
    exact (show ∀ j x, (shortBlock false j x).1 = (shortBlock true j x).1 by decide) _ _
  rw [far _ _ _ _ _ (by omega),far _ _ _ _ _ (by omega)]
  simp [u]


abbrev localMoves (n : ℕ) := Localized (graph n) 24 12

theorem detach : Leg (localMoves n) (origin n) (bridge a g false).play := by
  apply zone (k := 12) (A := throat n false) (w := pole n false) _ (throat_size n false)
    (throat_ball g false)
  intro x y w
  by_contra f
  exact different_tag (begins n) (bridge a g false).accepts w
    (north_only a g false x f).symm

theorem across : Leg (localMoves n) (bridge a g false).play (bridge a g true).play := by
  apply zone (k := 12) (A := throat n true) (w := pole n true) _ (throat_size n true)
    (throat_ball g true)
  intro x y w
  by_contra f
  exact different_tag (bridge a g false).accepts (bridge a g true).accepts w
    (south_only a g x f)

theorem restore : Leg (localMoves n) (bridge a g true).play (launch a).play := by
  apply zone (k := 12) (A := throat n false) (w := pole n false) _ (throat_size n false)
    (throat_ball g false)
  intro x y w
  by_contra f
  exact different_tag (bridge a g true).accepts (launch a).accepts w (north_only a g true x f)

include g in
theorem local_launch : Relation.ReflTransGen (Paid (localMoves n) 1)
    (origin n,value (origin n)) ((launch a).play,value (launch a).play) := by
  let f := (bridge a g false).play
  let t := (bridge a g true).play
  have x : value f = 4 := bridge_rank a g false
  have y : value t = 4 := bridge_rank a g true
  have z : value (launch a).play = 2 := active a (Ready.zero n) (Nat.zero_le n)
  rw [z,origin_rank]
  have first : Paid (localMoves n) 1 (origin n,2) (f,2) :=
    ⟨detach a g,by simp [x],by simp [x]⟩
  have second : Paid (localMoves n) 1 (f,2) (t,2) :=
    ⟨across a g,by simp [y],by simp [y]⟩
  have last : Paid (localMoves n) 1 (t,2) ((launch a).play,2) :=
    ⟨restore a g,by simp [z],by simp [z]⟩
  exact .tail (.tail (.single first) second) last

end
end FourColor.Augment.Local.Polar
