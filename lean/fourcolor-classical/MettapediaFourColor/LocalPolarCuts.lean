import MettapediaFourColor.LocalPolarRows

/-! Charging each crossing once -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

abbrev Edges (n : ℕ) := Finset (Sym2 (V n))
variable {S : Finset (V n)} {C : Edges n}

def Border (S : Finset (V n)) (C : Edges n) : Prop :=
  ∀ ⦃u v⦄, (graph n).Adj u v → (u ∈ S ↔ v ∈ S) ∨ s(u,v) ∈ C

theorem Border.flip (p : Border S C) : Border Sᶜ C := by
  intro u v e
  simpa only [Finset.mem_compl] using (p e).imp_left not_congr

def ceilAt (b : Bool) : Sym2 (V n) → ℕ :=
  Sym2.lift ⟨fun v w => max (level b v) (level b w),fun _ _ => max_comm _ _⟩

def floorAt (b : Bool) : Sym2 (V n) → ℕ :=
  Sym2.lift ⟨fun v w => min (level b v) (level b w),fun _ _ => min_comm _ _⟩

@[simp] theorem ceil_pair (b : Bool) (x y : V n) :
    ceilAt b s(x,y) = max (level b x) (level b y) := rfl
@[simp] theorem floor_pair (b : Bool) (x y : V n) :
    floorAt b s(x,y) = min (level b x) (level b y) := rfl

def interior (C : Edges n) (b : Bool) (i : ℕ) :=
  C.filter fun e => ceilAt b e ≤ i+1
def wires (C : Edges n) (b : Bool) (i : ℕ) :=
  C.filter fun e => ceilAt b e ≤ i+2 ∧ floorAt b e ≤ i+1
def below (S : Finset (V n)) (b : Bool) (i : ℕ) :=
  S.filter fun v => level b v ≤ i+1
def stripe (S : Finset (V n)) (b : Bool) (i : ℕ) : Bits :=
  fun x => decide (row n b i x ∈ S)
def incoming (S : Finset (V n)) (b : Bool) (i : ℕ) : Bits :=
  fun x => decide (upstream n b i x ∈ S)

theorem shift (S : Finset (V n)) (b : Bool) (i : ℕ) :
    incoming S b (i+1) = outBits (stripe S b i) := by
  funext x
  rcases x with ⟨_|_,j⟩ <;> rfl

theorem extend_le {α β : Type} [DecidableEq α] {s t : Finset α} {U : Finset β}
    (f : β → α) (h : Function.Injective f) (a : s ⊆ t) (p : ∀ i ∈ U, f i ∈ t)
    (q : ∀ i ∈ U, f i ∉ s) : s.card + U.card ≤ t.card := by
  have d : Disjoint s (U.image f) := Finset.disjoint_left.mpr fun _ m e => by
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp e
    exact q i u m
  have e := Finset.card_le_card (Finset.union_subset a (Finset.image_subset_iff.mpr p))
  rwa [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ h] at e

theorem Border.in_count (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ n) :
    (interior C b i).card + changes (incoming S b i) (stripe S b i) ≤ (wires C b i).card := by
  apply extend_le (fun x => s(row n b i x,upstream n b i x))
  · intro x y e
    rcases Sym2.eq_iff.mp e with u|u
    · exact row_inj _ _ _ u.1
    have := congrArg (level b) u.1
    rw [row_height _ a,before_height _ a] at this
    omega
  · intro e z
    obtain ⟨h,f⟩ := Finset.mem_filter.mp z
    refine Finset.mem_filter.mpr ⟨h,by omega,?_⟩
    induction e using Sym2.ind with
    | _ v w => rw [ceil_pair] at f; rw [floor_pair]; omega
  · intro x u
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · apply (p (wire_adj b a x)).resolve_left
      intro e
      exact (Finset.mem_filter.mp u).2 (by simp only [incoming,stripe,e])
    simp [row_height _ a,before_height _ a]
  intro x _
  simp [interior,row_height _ a]

theorem Border.rung_count (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ n) :
    (wires C b i).card + splitRungs (stripe S b i) ≤ (interior C b (i+1)).card := by
  apply extend_le (fun t => s(row n b i (false,t),row n b i (true,t)))
  · intro x y e
    rcases Sym2.eq_iff.mp e with u|u
    · exact (Prod.mk.inj (row_inj _ _ _ u.1)).2
    exact Bool.false_ne_true (Prod.mk.inj (row_inj _ _ _ u.1)).1 |>.elim
  · intro e z
    obtain ⟨h,f,_⟩ := Finset.mem_filter.mp z
    exact Finset.mem_filter.mpr ⟨h,f⟩
  · intro x u
    refine Finset.mem_filter.mpr ⟨?_,by rw [ceil_pair,row_height _ a,row_height _ a,max_self]⟩
    apply (p (rung_adj b a x)).resolve_left
    intro e
    exact (Finset.mem_filter.mp u).2 (by simp only [stripe,e])
  intro x _
  simp [wires,row_height _ a]

end
end FourColor.Augment.Local.Polar
