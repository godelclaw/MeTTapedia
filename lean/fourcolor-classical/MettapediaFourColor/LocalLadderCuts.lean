import MettapediaFourColor.LocalLadderLayers
import MettapediaFourColor.LocalLadderBudget

/-! A cut pays for each meridian change and each split rung exactly once. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Edges (k : ℕ) := Finset (Sym2 (V k))
variable {S : Finset (V k)} {C : Edges k}

def Border (S : Finset (V k)) (C : Edges k) : Prop :=
  ∀ ⦃u v⦄, (graph k).Adj u v → (u ∈ S ↔ v ∈ S) ∨ s(u,v) ∈ C

theorem Border.flip (p : Border S C) : Border Sᶜ C := by
  intro u v e
  simpa only [Finset.mem_compl] using (p e).imp_left not_congr

def ceilAt (b : Bool) : Sym2 (V k) → ℕ :=
  Sym2.lift ⟨fun v w => max (level b v) (level b w),fun _ _ => max_comm _ _⟩

def floorAt (b : Bool) : Sym2 (V k) → ℕ :=
  Sym2.lift ⟨fun v w => min (level b v) (level b w),fun _ _ => min_comm _ _⟩

@[simp] theorem ceil_pair (b : Bool) (x y : V k) :
    ceilAt b s(x,y) = max (level b x) (level b y) := rfl
@[simp] theorem floor_pair (b : Bool) (x y : V k) :
    floorAt b s(x,y) = min (level b x) (level b y) := rfl

def interior (C : Edges k) (b : Bool) (i : ℕ) :=
  C.filter fun e => ceilAt b e ≤ i
def wires (C : Edges k) (b : Bool) (i : ℕ) :=
  C.filter fun e => ceilAt b e ≤ i+1 ∧ floorAt b e ≤ i
def below (S : Finset (V k)) (b : Bool) (i : ℕ) :=
  S.filter fun v => level b v ≤ i

def stripe (S : Finset (V k)) (b : Bool) (i : ℕ) :=
  Finset.univ.filter fun j => row k b i j ∈ S
def incoming (S : Finset (V k)) (b : Bool) (i : ℕ) :=
  Finset.univ.filter fun j => upstream k b i j ∈ S

theorem shift (S : Finset (V k)) (b : Bool) (i : ℕ) :
    incoming S b (i+1) = stripe S b i := rfl

theorem extend_le {α β : Type} [DecidableEq α] {s t : Finset α} {U : Finset β}
    (f : β → α) (h : Set.InjOn f U) (a : s ⊆ t) (p : ∀ i ∈ U, f i ∈ t)
    (q : ∀ i ∈ U, f i ∉ s) : s.card + U.card ≤ t.card := by
  have d : Disjoint s (U.image f) := Finset.disjoint_left.mpr fun _ m e => by
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp e
    exact q i u m
  have e := Finset.card_le_card (Finset.union_subset a (Finset.image_subset_iff.mpr p))
  rwa [Finset.card_union_of_disjoint d,Finset.card_image_of_injOn h] at e

theorem Border.in_count (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ h k) :
    (interior C b i).card + (changes (incoming S b i) (stripe S b i)).card ≤
      (wires C b i).card := by
  apply extend_le (fun x => s(row k b i x,upstream k b i x))
  · intro x _ y _ e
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
      simp [changes,incoming,stripe,e] at u
    simp [row_height _ a,before_height _ a]
  intro x _
  simp [interior,row_height _ a]

theorem Border.rung_count (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ h k) :
    (wires C b i).card + (solo i (stripe S b i)).card ≤ (interior C b (i+1)).card := by
  apply extend_le (fun t => s(row k b i t,row k b i (mate i t)))
  · intro x f y g e
    rcases Sym2.eq_iff.mp e with u|u
    · exact row_inj _ _ _ u.1
    have j := row_inj _ _ _ u.1
    exact ((Finset.mem_filter.mp g).2 (j ▸ (Finset.mem_filter.mp f).1)).elim
  · intro e z
    obtain ⟨h,f,_⟩ := Finset.mem_filter.mp z
    exact Finset.mem_filter.mpr ⟨h,f⟩
  · intro x u
    refine Finset.mem_filter.mpr ⟨?_,by rw [ceil_pair,row_height _ a,row_height _ a,max_self]⟩
    apply (p (rung_adj b a x)).resolve_left
    intro e
    simp [solo,stripe,e] at u
  intro x _
  simp [wires,row_height _ a]

end
end FourColor.Augment.Local.Ladder
