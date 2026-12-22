import MettapediaFourColor.LocalLadderSockets

/-! A doubled meridian at one post never feeds both ends of a first rung. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def contacts (S : Finset (V k)) (b q : Bool) :=
  (posts S b q).image (post b q)

def bank (S : Finset (V k)) (b : Bool) := contacts S b false ∪ contacts S b true

theorem bank_bound (S : Finset (V k)) (b : Bool) :
    (bank S b).card ≤ (posts S b false).card + (posts S b true).card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem bank_post (S : Finset (V k)) (b : Bool) (j : I k) (v : j ∈ incoming S b 0) :
    cap b j ∈ bank S b := by
  obtain ⟨q,i,rfl⟩ := every b j
  simp only [incoming,Finset.mem_filter,Finset.mem_univ,true_and,upstream,cap_col] at v
  have e : post b q (socket i) ∈ contacts S b q :=
    Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,rfl⟩
  rw [cap_col]
  cases q
  · exact Finset.mem_union_left _ e
  exact Finset.mem_union_right _ e

theorem bank_all (S : Finset (V k)) (b : Bool) :
    (below S b 0).card ≤ (posts S b false).card + (ties S b false).card +
      (posts S b true).card + (ties S b true).card := by
  let D q := (ties S b q).image (tie b q)
  have f : below S b 0 ⊆ bank S b ∪ (D false ∪ D true) := by
    intro x h
    obtain ⟨p,v⟩ := Finset.mem_filter.mp h
    rcases x with ⟨t,j⟩|⟨a,q,i⟩|⟨a,q,y⟩
    · simp [level] at v
    · have e : b = a := by simp only [level] at v; split at v <;> first | assumption | omega
      subst a
      apply Finset.mem_union_left
      have u : post b q i ∈ contacts S b q :=
        Finset.mem_image.mpr ⟨i,by simp [posts,post,p],rfl⟩
      cases q
      · exact Finset.mem_union_left _ u
      exact Finset.mem_union_right _ u
    have e : b = a := by simp only [level] at v; split at v <;> first | assumption | omega
    subst a
    apply Finset.mem_union_right
    have u : tie b q y ∈ D q := Finset.mem_image.mpr ⟨y,by simp [ties,tie,p],rfl⟩
    cases q
    · exact Finset.mem_union_left _ u
    exact Finset.mem_union_right _ u
  have g : (D false ∪ D true).card ≤ (ties S b false).card + (ties S b true).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have := (Finset.card_le_card f).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (bank_bound S b) g))
  omega

theorem mate_diff (j : I k) : cap false j ≠ cap false (mate 0 j) := by
  have a (i : I k) (e : east 0 i) : cap false i ≠ cap false (next i) := by
    intro u
    have := even k
    unfold east at e
    simp only [cap,post,localAt,Bool.false_eq_true,ite_false,Sum.inr.injEq,Sum.inl.injEq,
      Prod.mk.injEq,splitAt,socket,foldAt,next,Fin.ext_iff,decide_eq_decide] at u
    split_ifs at u <;> omega
  unfold mate
  split
  · exact a j ‹_›
  simpa only [next_prev] using (a (prev j) ((east_prev _ _).mpr ‹_›)).symm

theorem post_pair (b : Bool) (j : I k) : cap b j ≠ cap b (mate 0 j) := by
  cases b
  · exact mate_diff j
  have u := mate_diff (swap j)
  rw [mate_flip] at u
  simpa [cap,post,localAt] using u

theorem single (S : Finset (V k)) (b : Bool)
    (l : (posts S b false).card + (posts S b true).card ≤ 1) :
    (pairs 0 (incoming S b 0)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  by_contra v
  obtain ⟨j,s⟩ := Finset.nonempty_iff_ne_empty.mpr v
  obtain ⟨a,_,d⟩ := Finset.mem_filter.mp s
  exact post_pair b j (Finset.card_le_one.mp ((bank_bound S b).trans l)
    _ (bank_post S b _ a) _ (bank_post S b _ d))

end
end FourColor.Augment.Local.Ladder
