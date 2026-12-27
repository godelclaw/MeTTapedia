import Mettapedia.Combinatorics.WitnessRigidity.TournamentOrderSplit

/-!
# A simultaneous interval order for all tournament modules
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
open Finset
open scoped Classical

variable {A : Type*} {T : A → A → Prop} {s : Finset A} {B : A → Prop}
variable {f g : A → ℕ} {a b c p : A}

noncomputable section

theorem Tournament.combine (ht : Tournament T) (hp : p ∈ s)
    (lo : Layout T (left s T p) f) (hi : Layout T (right s T p) g) :
    ∃ r, Split s T p r := by
  let m := (left s T p).sup f + 1
  let r (a : A) := if T a p then f a else if T p a then m+1+g a else m
  have ep : r p = m := by simp [r,ht.irr]
  have el (a) (ha : a ∈ left s T p) : r a = f a := by
    simp [r,(mem_left.mp ha).2]
  have er (a) (ha : a ∈ right s T p) : r a = m+1+g a := by
    have h := (mem_right.mp ha).2
    simp [r,h,ht.asymm h]
  have fl (a) (ha : a ∈ s) (h : T a p) : r a < r p := by
    have hl := mem_left.mpr ⟨ha,h⟩
    rw [ep,el _ hl]
    exact Nat.lt_succ_of_le (le_sup hl)
  have gr (a) (ha : a ∈ s) (h : T p a) : r p < r a := by
    rw [ep,er _ (mem_right.mpr ⟨ha,h⟩)]
    omega
  refine ⟨r,hp,?_,?_,?_,?_⟩
  · intro a ha
    refine ⟨fun h => ?_,fl a ha⟩
    have ne : a ≠ p := fun e => h.ne (congrArg r e)
    exact (ht.swap _ _ ne).mpr fun h' => h.not_ge (gr _ ha h').le
  · intro a ha
    refine ⟨fun h => ?_,gr a ha⟩
    have ne : p ≠ a := fun e => h.ne (congrArg r e)
    exact (ht.swap _ _ ne).mpr fun h' => h.not_ge (fl _ ha h').le
  · exact lo.replace fun x hx y hy => by rw [el x hx,el y hy]
  · exact hi.replace fun x hx y hy => by rw [er x hx,er y hy]; omega

theorem Tournament.layout (ht : Tournament T) (s : Finset A) :
    ∃ f, Layout T s f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
    · subst s
      exact ⟨fun _ => 0,⟨by simp,by simp [Across],by simp [Interval]⟩⟩
    have hl : left s T p ⊂ s :=
      ⟨filter_subset _ _,fun h => ht.irr p (mem_left.mp (h hp)).2⟩
    have hr : right s T p ⊂ s :=
      ⟨filter_subset _ _,fun h => ht.irr p (mem_right.mp (h hp)).2⟩
    obtain ⟨_,lo⟩ := ih _ hl
    obtain ⟨_,hi⟩ := ih _ hr
    obtain ⟨r,h⟩ := ht.combine hp lo hi
    exact ⟨r,h.layout ht⟩

def Consecutive [LinearOrder A] (B : A → Prop) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → B x → B z → B y

theorem Tournament.order [Fintype A] (ht : Tournament T) :
    ∃ _ord : LinearOrder A, ∀ B, Uniform T univ B → Consecutive B := by
  obtain ⟨r,hr⟩ := ht.layout univ
  have inj : Function.Injective r := fun _ _ he =>
    hr.sep _ (mem_univ _) _ (mem_univ _) he
  let ord := LinearOrder.lift' r inj
  refine ⟨ord,fun B hb x y z hxy hyz hx hz => ?_⟩
  rcases hxy.eq_or_lt with rfl|hxy
  · exact hx
  rcases hyz.eq_or_lt with rfl|hyz
  · exact hz
  exact hr.convex B hb x (mem_univ _) y (mem_univ _) z (mem_univ _) hxy hyz hx hz

end

end Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
