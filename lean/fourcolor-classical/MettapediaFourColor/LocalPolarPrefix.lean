import MettapediaFourColor.LocalPolarCuts

/-! How much of a shore fits between a pole and an empty row? -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def headBits (t : T → Bool) : Bits
  | (false,j) => t j
  | (true,j) => t (j+1)

def headSize (v : Bool) (t : T → Bool) :=
  (if v then 1 else 0) + (Finset.univ.filter fun j => t j = true).card

def headCost (v : Bool) (t : T → Bool) :=
  (Finset.univ.filter fun j => v ≠ t j).card

theorem first_bound (v : Bool) (t : T → Bool) :
    Bound (headCost v t + wt (headBits t)) (headSize v t) (headBits t) := by
  let f (x y z : Bool) : T → Bool := fun i => if i = 0 then x else if i = 1 then y else z
  have start : ∀ a x y z, Bound (headCost a (f x y z) + wt (headBits (f x y z)))
      (headSize a (f x y z)) (headBits (f x y z)) := by
    unfold Bound headCost headSize wt both f
    decide +kernel
  have e : t = f (t 0) (t 1) (t 2) := by funext j; fin_cases j <;> rfl
  rw [e]
  apply start

variable {S : Finset (V n)} {C : Edges n}

def Budget (S : Finset (V n)) (C : Edges n) (b : Bool) (i : ℕ) : Prop :=
  ∃ a c, (below S b i).card ≤ a ∧ c ≤ (interior C b i).card ∧
    Bound (c + wt (incoming S b i)) a (incoming S b i)

theorem Border.begin_budget (p : Border S C) (b : Bool) : Budget S C b 0 := by
  let v := decide (pole n b ∈ S)
  let t (j : T) := decide (tip n b j ∈ S)
  refine ⟨headSize v t,headCost v t,?_,?_,?_⟩
  · let U : Finset (V n) := if v then {pole n b} else ∅
    let A := Finset.univ.filter fun j => t j = true
    have d : below S b 0 ⊆ U ∪ A.image (tip n b) := by
      intro x m
      obtain ⟨h,f⟩ := Finset.mem_filter.mp m
      rcases cap_cases b f with rfl|⟨j,rfl⟩
      · exact Finset.mem_union_left _ (by simp [U,v,h])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,by simp [A,t,h],rfl⟩)
    have z := (Finset.card_le_card d).trans (Finset.card_union_le _ _)
    have l : U.card = if v then 1 else 0 := by simp [U]; split <;> simp
    rw [l] at z
    exact z.trans (Nat.add_le_add_left Finset.card_image_le _)
  · apply Finset.card_le_card_of_injOn (fun j => s(pole n b,tip n b j))
    · intro j u
      refine Finset.mem_filter.mpr ⟨?_,by simp [cap_height,tip_height]⟩
      apply (p (cap_adj n b j)).resolve_left
      intro e
      exact (Finset.mem_filter.mp u).2 (by simp [v,t,e])
    intro j _ k _ e
    rcases Sym2.eq_iff.mp e with d|d
    · exact tip_inj n b d.2
    have z := congrArg (level b) d.1
    simp [cap_height,tip_height] at z
  have e : incoming S b 0 = headBits t := by funext x; rcases x with ⟨_|_,i⟩ <;> rfl
  rw [e]
  apply first_bound

theorem Border.budget (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ n) : Budget S C b i := by
  induction i with
  | zero => exact p.begin_budget b
  | succ i ih =>
    obtain ⟨m,c,t,u,h⟩ := ih (by omega)
    have y : i ≤ n := by omega
    let z := stripe S b i
    refine ⟨m + wt z,c + changes (incoming S b i) z + splitRungs z,?_,?_,?_⟩
    · let A := Finset.univ.filter fun x => z x = true
      have d : below S b (i+1) ⊆ below S b i ∪ A.image (row n b i) := by
        intro x w
        obtain ⟨e,f⟩ := Finset.mem_filter.mp w
        by_cases j : level b x ≤ i+1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,j⟩)
        obtain ⟨idx,rfl⟩ := row_cases b y (v := x) (by omega)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx,by simp [A,z,stripe,e],rfl⟩)
      exact (Finset.card_le_card d).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add t Finset.card_image_le))
    · exact le_trans (Nat.add_le_add ((Nat.add_le_add u le_rfl).trans
        (p.in_count b y)) le_rfl) (p.rung_count b y)
    rw [shift]
    exact h.step z


def Blank (S : Finset (V n)) (b : Bool) (i : ℕ) := ∀ v, level b v = i+2 → v ∉ S

theorem Border.half (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ n)
    (h : Blank S b i) (l : (wires C b i).card ≤ 5) :
    let m := (below S b i).card
    let d := (wires C b i).card
    m ≤ 5 ∧ (d ≤ 4 → m ≤ 2) ∧ (d ≤ 2 → m = 0) := by
  obtain ⟨m,c,t,u,e⟩ := p.budget b a
  have z : changes (incoming S b i) (stripe S b i) = wt (incoming S b i) := by
    have r (x) : stripe S b i x = false := by simp [stripe,h _ (row_height b a x)]
    simp [changes,r,wt]
  have v := p.in_count b a
  rw [z] at v
  unfold Bound at e
  dsimp only
  omega

end
end FourColor.Augment.Local.Polar
