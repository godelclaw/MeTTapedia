import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutScope

/-!
# From maximum boundary size to a common family of shared views
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {R : Bits I → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {r n : ℕ}

/-- Width counts each input once at a cut if it occurs on both sides. -/
def Narrow (r : ℕ) (a : Scheme Y I) (B : Finset I) : Prop :=
  (scope a ∩ B).card ≤ r ∧
  match a with
  | neg c => Narrow r c B
  | meet c d | join c d => Narrow r c (B ∪ scope d) ∧ Narrow r d (B ∪ scope c)
  | _ => True

theorem Tracks.children {c : Scheme Y I} (h : Tracks R c B)
    {g : Bool → Bool → Bool} (he : ∀ x y, evalAt c x y = g (evalAt a x y) (evalAt b x y)) :
    Tracks R a (B ∪ scope b) ∧ Tracks R b (B ∪ scope a) := by
  constructor
  · intro x z hh y hy
    apply h x z (hh.sub subset_union_left)
    rw [he,he,hy,(hh.sub subset_union_right).eval y]
  intro x z hh y hy
  apply h x z (hh.sub subset_union_left)
  rw [he,he,hy,(hh.sub subset_union_right).eval y]

theorem Tracks.inside (h : Tracks R a B) (hN : Narrow r a B) :
    Built (fun U => Shared U R (2^r) 2) (scope a) := by
  induction a generalizing B with
  | atom => exact .small (h.both hN.1) (by simp [scope])
  | bit c => exact .small (h.both hN.1) (by cases c <;> simp [scope])
  | neg a ih =>
    rw [scope_neg]
    exact ih (fun x z he y hy => h x z he y (congrArg Bool.not hy)) hN.2
  | meet a b ih ig =>
    have hh := h.both hN.1
    rw [scope_meet] at hh ⊢
    obtain ⟨hl,hr⟩ := h.children (a := a) (b := b) (g := Bool.and) (fun _ _ => rfl)
    exact Built.combine hh (ih hl hN.2.1) (ig hr hN.2.2)
  | join a b ih ig =>
    have hh := h.both hN.1
    rw [scope_join] at hh ⊢
    obtain ⟨hl,hr⟩ := h.children (a := a) (b := b) (g := Bool.or) (fun _ _ => rfl)
    exact Built.combine hh (ih hl hN.2.1) (ig hr hN.2.2)

theorem Tracks.whole [Fintype I] (h : Tracks R a ∅) (hN : Narrow r a ∅) :
    Built (fun U => Shared U R (2^r) 2) univ := by
  have hh : Shared univ R (2^r) 2 := by
    refine shared_of_finite (fun _ => ()) (fun x y => evalAt a x y)
      (by simpa using Nat.one_le_two_pow (n := r)) (by simp) ?_
    intro x z _ y hy
    rw [show splice univ x z = x by ext; simp [splice]]
    exact h x z (by simp [AgreeOn]) y hy
  have hm : Built (fun U => Shared U R (2^r) 2) (scope a)ᶜ := by
    apply Built.all
    intro U hu
    refine shared_of_finite (fun _ => ()) (fun _ _ => false)
      (by simpa using Nat.one_le_two_pow (n := r)) (by simp) ?_
    intro x z _ y _
    apply h _ _ (by simp [AgreeOn])
    apply AgreeOn.eval
    intro i hi
    exact ite_eq_right (fun hm => mem_compl.mp (hu hm) hi)
  have he := Built.combine (U := scope a) (V := (scope a)ᶜ)
    (D := fun U => Shared U R (2^r) 2) (by simpa using hh) (h.inside hN) hm
  simpa using he

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
