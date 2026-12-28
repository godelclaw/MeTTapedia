import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostSharp

/-!
# Duality preserves essential width and both gate counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

def opposite (S : Pool X) := S.image GateBudget.flip

theorem mem_opposite (hp : p ∈ S) : GateBudget.flip p ∈ opposite S := mem_image.mpr ⟨p,hp,rfl⟩

@[simp] theorem flip_twice (p : X → Bool) : GateBudget.flip (GateBudget.flip p) = p := by
  funext x
  simp [GateBudget.flip]

@[simp] theorem twice (S : Pool X) : opposite (opposite S) = S := by
  ext p
  simp [opposite]

theorem opposite_constants : opposite (constants X) = constants X := by
  have he (b : Bool) : GateBudget.flip (fun _ : X => b) = (fun _ => !b) := rfl
  simp [opposite,constants,he,Finset.pair_comm]

theorem starts (S : Pool X) : opposite (start S) = start (opposite S) := by
  unfold start
  simp only [opposite,image_union]
  rw [show (constants X).image GateBudget.flip = constants X from opposite_constants]

theorem opp_insert (p : X → Bool) (S : Pool X) :
    opposite (insert p S) = insert (GateBudget.flip p) (opposite S) := by simp [opposite]

theorem opp_op (op : Bool) (p q : X → Bool) :
    GateBudget.flip (binary op p q) = binary (!op) (GateBudget.flip p) (GateBudget.flip q) := by
  funext x
  cases op <;> simp [GateBudget.flip,binary]

theorem invert (h : Builds S T k n) : Builds (opposite S) (opposite T) k n := by
  induction h with
  | stop => exact .stop _
  | bin op hp hq _ ih =>
    rw [opp_insert,opp_op] at ih
    exact .bin _ (mem_opposite hp) (mem_opposite hq) ih
  | inv hp _ ih =>
    rw [opp_insert] at ih
    exact .inv (mem_opposite hp) ih

theorem cost_dual (h : Cost S f k n) : Cost (opposite S) (GateBudget.flip f) k n := by
  obtain ⟨U,hu,hf⟩ := h
  have hg := invert hu
  rw [starts] at hg
  exact ⟨_,hg,mem_opposite hf⟩

theorem varies_dual (p : X → Bool) : Varies (GateBudget.flip p) ↔ Varies p := by
  simp [Varies,GateBudget.flip]

theorem opposite_live (S : Pool X) : live id (opposite S) = opposite (live id S) := by
  ext w
  simp only [live,opposite,mem_image,mem_filter,varies_id]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    exact ⟨p,⟨hp,(varies_dual _).mp h⟩,rfl⟩
  · rintro ⟨p,⟨hp,h⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,(varies_dual _).mpr h⟩

theorem essential_dual (h : Essential S f m) : Essential (opposite S) (GateBudget.flip f) m := by
  intro U hu hd
  have hs : opposite U ⊆ start S := by
    have hh : opposite U ⊆ opposite (start (opposite S)) := image_mono _ hu
    rwa [starts,twice] at hh
  have he : Determines (opposite U) {f} := by
    intro x y he g hg
    obtain rfl := mem_singleton.mp hg
    have hh : Agree U x y := by
      intro q hq
      simpa [GateBudget.flip] using he _ (mem_opposite hq)
    simpa [GateBudget.flip] using hd hh _ (mem_singleton_self _)
  have hc := h _ hs he
  rw [opposite_live] at hc
  exact hc.trans card_image_le

def reverse (A : Block X) : Block X where
  raw := opposite A.raw
  out := GateBudget.flip A.out
  width := A.width
  needed := essential_dual A.needed
  varies := (varies_dual _).mpr A.varies

theorem rev_rev (A : Block X) : reverse (reverse A) = A := by
  cases A
  simp [reverse]

theorem hard_dual {A : Block X} {d : ℕ} (h : Hard A k d) :
    Hard (reverse A) k d := by
  intro i n hi hc
  have hh := cost_dual hc
  change Cost (opposite (opposite A.raw)) (GateBudget.flip (GateBudget.flip A.out)) i n at hh
  rw [twice,flip_twice] at hh
  exact h hi hh

theorem seen_reverse {x y : X} (h : Seen S x y) : Seen (opposite S) y x := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have he := h q hq
  change (!q y) ≤ (!q x)
  cases hx : q x <;> cases hy : q y <;> simp_all

theorem opp_section (e : Y → X) (S : Pool X) :
    live e (opposite S) = opposite (live e S) := by
  ext w
  simp only [live,opposite,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    exact ⟨p,⟨hp,(varies_dual (p ∘ e)).mp h⟩,rfl⟩
  · rintro ⟨p,⟨hp,h⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,(varies_dual (p ∘ e)).mpr h⟩

theorem window_dual {A : Block X} {B : Block Y} (h : Window A B e) :
    Window (reverse A) (reverse B) e := by
  constructor
  · exact congrArg GateBudget.flip h.same
  · intro w hw
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      change p ∈ start (opposite A.raw) at hp
      rw [← starts] at hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      change GateBudget.flip (q ∘ e) ∈ start (opposite B.raw)
      rw [← starts]
      exact mem_opposite (h.inputs (pull_wire _ hq))
    exact mem_union_right _ hw
  · change (live e (start (opposite A.raw))).card ≤ B.width
    rw [← starts,opp_section]
    exact card_image_le.trans h.count

theorem fall_at {A : Block X} {B : Block Y} {d : ℕ}
    (w : Window A B e) (h : Hard B k d)
    (hf : ∀ y, B.out y = true → ∃ C : Block Z, ∃ u, Window A C u ∧
      (∀ z, Seen A.raw (u z) (e y)) ∧ Hard C k d) : Hard A (k+1) d := by
  suffices hh : Hard (reverse A) (k+1) d by simpa [rev_rev] using hard_dual hh
  apply rise_at (Z := Z) (window_dual w) (hard_dual h)
  intro y hy
  have he : B.out y = true := by
    change (!B.out y) = false at hy
    simpa using hy
  obtain ⟨C,u,h₁,h₂,h₃⟩ := hf y he
  exact ⟨reverse C,u,window_dual h₁,fun z => seen_reverse (h₂ z),hard_dual h₃⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
