import MettapediaFourColor.LocalRails

/-!
# Mixing without enumerating words

Deterministically cycling an equal pair gives a permutation. If the set
of possible words has not grown after one meeting, it was closed under
both ways to change the pair, and has not changed at all. A pass in
which every left rail meets every right rail therefore either grows the
set or admits every balanced word. The order can vary between passes.
-/
namespace FourColor.Augment.Local.Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} [Fintype I] {s : Event I} {w u : Word I} {A : Finset (Word I)}
  {l : List (Event I)}

def step (s : Event I) (A : Finset (Word I)) : Finset (Word I) :=
  Finset.univ.filter fun u => ∃ w ∈ A, Join s w u

theorem member : u ∈ step s A ↔ ∃ w ∈ A, Join s w u := by simp [step]

theorem grow (s : Event I) (A : Finset (Word I)) : A.card ≤ (step s A).card :=
  Finset.card_le_card_of_injOn (jump s) (fun w h => member.mpr ⟨_,h,jump_join s w⟩)
    (jump_inj s).injOn

theorem flat (e : (step s A).card = A.card) : step s A = A := by
  classical
  have eq : A.image (jump s) = step s A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u h
      obtain ⟨w,a,rfl⟩ := Finset.mem_image.mp h
      exact member.mpr ⟨_,a,jump_join _ _⟩
    rw [Finset.card_image_of_injective _ (jump_inj _),e]
  have keep (w) (m : w ∈ A) : jump s w ∈ A := by
    have t : jump s (jump s w) ∈ step s A := member.mpr ⟨_,m,jump_two _ _⟩
    obtain ⟨u,i,h⟩ := Finset.mem_image.mp (eq.symm ▸ t)
    exact jump_inj s h ▸ i
  apply Finset.eq_of_subset_of_card_le _ e.ge
  rw [← eq]
  exact Finset.image_subset_iff.mpr keep

def run (A : Finset (Word I)) : List (Event I) → Finset (Word I)
  | [] => A
  | t :: ts => run (step t A) ts

theorem append (A : Finset (Word I)) (l r : List (Event I)) :
    run A (l ++ r) = run (run A l) r := by
  induction l generalizing A with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem grows (l : List (Event I)) (A : Finset (Word I)) : A.card ≤ (run A l).card := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons t _ ih => exact (grow t A).trans (ih _)

theorem stagnant (e : (run A l).card = A.card) :
    run A l = A ∧ ∀ t ∈ l, step t A = A := by
  induction l with
  | nil => simp [run]
  | cons s l ih =>
    rw [run] at e ⊢
    have h := flat (le_antisymm ((grows l (step s A)).trans_eq e) (grow s A))
    rw [h] at e ⊢
    have r := ih e
    exact ⟨r.1,fun t m => (List.mem_cons.mp m).elim (fun k => k.symm ▸ h) (r.2 t)⟩

def Complete (l : List (Event I)) := ∀ t, t ∈ l

def Shut (A : Finset (Word I)) := ∀ t, step t A = A

theorem Shut.same (h : Shut A) (a : Join s w u) : w ∈ A ↔ u ∈ A :=
  ⟨fun m => h s ▸ member.mpr ⟨w,m,a⟩,fun m => h s ▸ member.mpr ⟨u,m,a.rev⟩⟩

theorem missing (h : Balanced w) (a : ¬ ∀ i, w i = 0) :
    ∃ s : Event I, w (left s) = w (right s) ∧ w (left s) ≠ 0 := by
  push Not at a
  obtain ⟨⟨b,i⟩,n⟩ := a
  let c := w (b,i)
  have f : 0 < number w b c :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have z : 0 < number w true c := by cases b <;> first | exact f | rwa [h c]
  have k : 0 < number w false c := by rwa [← h c]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp z
  obtain ⟨y,hy⟩ := Finset.card_pos.mp k
  have d : w (true,x) = c := (Finset.mem_filter.mp hx).2
  exact ⟨(x,y),d.trans (Finset.mem_filter.mp hy).2.symm,d.trans_ne n⟩

theorem Shut.constant {w : Word I} (h : Shut A) (b : Balanced w) :
    w ∈ A ↔ (fun _ => 0) ∈ A := by
  by_cases e : ∀ i, w i = 0
  · rw [show w = (fun _ => 0) from funext e]
  obtain ⟨s,u,n⟩ := missing b e
  have j := paint_join u n
  exact (h.same j).trans (h.constant (j.balanced b))
termination_by Fintype.card I - number w true 0
decreasing_by
  have a := paint_count s w 0 0 true
  simp only [ite_true,ite_eq_right n] at a
  have c : number (paint s w 0) true 0 ≤ Fintype.card I := Finset.card_filter_le _ _ |>.trans
    (Finset.card_univ.le)
  omega

def words (I : Type) [Fintype I] := Finset.univ.filter (@Balanced I _)

theorem balanced_run (h : A ⊆ words I) : run A l ⊆ words I := by
  induction l generalizing A with
  | nil => exact h
  | cons t l ih =>
    apply ih
    intro w m
    obtain ⟨u,d,e⟩ := member.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.balanced (Finset.mem_filter.mp (h d)).2⟩

theorem pass (e : Complete l) (a : A.Nonempty) (h : A ⊆ words I) :
    run A l = words I ∨ A.card < (run A l).card := by
  by_cases b : A.card < (run A l).card
  · exact .inr b
  obtain ⟨d,k⟩ := stagnant (le_antisymm (not_lt.mp b) (grows l A))
  have shut : Shut A := fun s => k s (e s)
  obtain ⟨w,m⟩ := a
  refine .inl (d.trans (Finset.Subset.antisymm h ?_))
  intro u n
  exact (shut.constant (Finset.mem_filter.mp n).2).mpr
    ((shut.constant (Finset.mem_filter.mp (h m)).2).mp m)

theorem many (ls : List (List (Event I))) (all : ∀ l ∈ ls, Complete l)
    (a : A.Nonempty) (h : A ⊆ words I) :
    run A ls.flatten = words I ∨ A.card + ls.length ≤ (run A ls.flatten).card := by
  induction ls generalizing A with
  | nil => exact .inr (by simp [run])
  | cons l ls ih =>
    rw [List.flatten_cons,append]
    have b := grows l A
    have d := balanced_run (l := l) h
    rcases ih (fun s m => all s (List.mem_cons_of_mem l m))
      (Finset.card_pos.mp ((Finset.card_pos.mpr a).trans_le b)) d with done|more
    · exact .inl done
    rcases pass (all l (List.mem_cons_self ..)) a h with z|lt
    · left
      apply Finset.eq_of_subset_of_card_le (balanced_run d)
      rw [← z]
      exact grows _ _
    right
    rw [List.length_cons]
    omega

inductive Chain : List (Event I) → Word I → Word I → Prop
  | nil (u : Word I) : Chain [] u u
  | cons {t : Event I} {l : List (Event I)} {u v w : Word I}
      (a : Join t u v) (b : Chain l v w) : Chain (t :: l) u w

theorem trace (e : u ∈ run A l) : ∃ w ∈ A, Chain l w u := by
  induction l generalizing A with
  | nil => exact ⟨_,e,.nil _⟩
  | cons s l ih =>
    obtain ⟨x,m,k⟩ := ih (A := step s A) e
    obtain ⟨w,a,z⟩ := member.mp m
    exact ⟨w,a,.cons z k⟩

/-- Enough complete passes join any two balanced boundary words.
The length estimate counts possible words, not the cost of a proof. -/
theorem mixing (ls : List (List (Event I))) (all : ∀ l ∈ ls, Complete l)
    (long : (words I).card ≤ ls.length + 1) (a : Balanced w) (b : Balanced u) :
    Chain ls.flatten w u := by
  have sub : ({w} : Finset (Word I)) ⊆ words I :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
  have f : run {w} ls.flatten = words I := by
    rcases many ls all (Finset.singleton_nonempty w) sub with t|t
    · exact t
    apply Finset.eq_of_subset_of_card_le (balanced_run sub)
    rw [Finset.card_singleton] at t
    omega
  have e : u ∈ run {w} ls.flatten := by
    rw [f]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩
  obtain ⟨v,h,r⟩ := trace e
  rwa [Finset.mem_singleton.mp h] at r

theorem passes (ls : List (List (Event I))) (all : ∀ l ∈ ls, Complete l)
    (long : 9 ^ Fintype.card I ≤ ls.length + 1) (a : Balanced w) (b : Balanced u) :
    Chain ls.flatten w u := by
  refine mixing ls all ((Finset.card_le_univ _).trans (le_trans ?_ long)) a b
  simp only [Word,Port,Dye,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,pow_mul]
  exact le_rfl

end
end FourColor.Augment.Local.Rails
