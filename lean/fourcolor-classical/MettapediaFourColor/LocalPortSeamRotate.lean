import MettapediaFourColor.LocalPortSeamPreserve
import MettapediaFourColor.LocalPortFloodOrigin
import MettapediaFourColor.LocalPortHats

/-!
# Changing the origin and names in a locked annulus

A cyclic shift moves the actual boundary map. Each change of two
names is obtained by a sequence of exterior switches.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n : ℕ} [NeZero n] {u v r : Word n}

abbrev renameLike (u r : Word n) := ∀ i j, u i = u j ↔ r i = r j

omit [NeZero n] in
theorem renameLike.swap (h : renameLike u r) (a b : Ink) :
    renameLike (Equiv.swap a b ∘ u) r := by
  intro i j
  exact (Equiv.swap a b).injective.eq_iff.trans (h i j)

theorem Locked.rewriteRow (b : Locked u v) (e : renameLike u r) : ∃ t, Locked r t := by
  suffices each : ∀ s : Finset (Fin n),
      ∃ m t, Locked m t ∧ renameLike m r ∧ ∀ i ∈ s, m i = r i by
    obtain ⟨m,t,l,_,f⟩ := each Finset.univ
    rw [show r = m from funext fun i => (f i (Finset.mem_univ _)).symm]
    exact ⟨t,l⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨u,v,b,e,by simp⟩
  | @insert i s off ih =>
    obtain ⟨m,t,l,d,f⟩ := ih
    refine ⟨_,_,l.rename (m i) (r i),d.swap _ _,?_⟩
    intro j h
    rcases Finset.mem_insert.mp h with rfl|a
    · exact Equiv.swap_apply_left _ _
    by_cases eq : m j = m i
    · simp only [Function.comp_apply,eq,Equiv.swap_apply_left,(d j i).mp eq]
    have right : m j ≠ r i := (f j a).trans_ne (mt (d j i).mpr eq)
    exact (Equiv.swap_apply_of_ne_of_ne eq right).trans (f _ a)

def spin (u : Word n) (i : Fin n) : Word n := fun j => u (j+i)

private theorem step {w : Word (2 * 5)} (a : Fin 5) :
    corners (fun i => w (i + seam a)) = spin (corners w) a ∧
    hats (fun i => w (i + seam a)) = spin (hats w) a := by
  have b : ∀ i j : Fin 5, seam i + seam j = seam (i+j) ∧ hat i + seam j = hat (i+j) :=
    by decide +kernel
  exact ⟨funext fun i => congrArg w (b i a).1,funext fun i => congrArg w (b i a).2⟩

private theorem sameCount {w : Word (2 * 5)} (a : Fin 5) :
    (turns (fun i => w (i + seam a))).card = (turns w).card := by
  have iff (i : Fin 5) :
      i ∈ turns (fun k => w (k + seam a)) ↔ i+a ∈ turns w := by
    rw [mem_turns,mem_turns]
    change corners (fun k => w (k + seam a)) i ≠ corners (fun k => w (k + seam a)) (i+1) ↔ _
    rw [(step a).1]
    simp only [spin,corners,Function.comp_apply,add_right_comm i 1 a]
  apply Finset.card_bij (fun i _ => i+a)
  · exact fun i hi => (iff i).mp hi
  · exact fun _ _ _ _ e => add_right_cancel e
  intro b h
  exact ⟨b-a,(iff _).mpr (by rwa [sub_add_cancel]),sub_add_cancel _ _⟩

theorem Locked.rotate {u v : Word 5} (h : Locked u v) (a : Fin 5) :
    Locked (spin u a) (spin v a) := by
  cases h with
  | @ofField W _ H z p t no =>
    let d := fun k => z (k + seam a)
    have ta : Tight H d p := by
      refine ⟨Height.Flood.shift_divides t.disk _,?_,t.ok,?_⟩
      · intro i
        simp only [d,add_right_comm i 1 (seam a)]
        exact t.rim _
      intro q e
      exact (sameCount (w := p ∘ z) a).le.trans
        ((t.least _ e).trans (sameCount (w := q ∘ z) a).ge)
    rw [← (step a).1,← (step a).2]
    refine Locked.ofField ta ?_
    intro q e x f
    apply no q e (fun i => x (i-a))
    intro i
    have := f (i-a)
    have g : corners (q ∘ d) = spin (corners (q ∘ z)) a := (step (w := q ∘ z) a).1
    have l : hats (q ∘ d) = spin (hats (q ∘ z)) a := (step (w := q ∘ z) a).2
    change x (i-a) ≠ x (i-a+1) ∧ x (i-a) ≠ corners (q ∘ d) (i-a) ∧
      x (i-a) ≠ hats (q ∘ d) (i-a) ∧ x (i-a) ≠ corners (q ∘ d) (i-a+1) at this
    simp only [g,l,spin,show i-a+1 = i+1-a by abel,sub_add_cancel] at this
    exact this

end
end FourColor.Augment.Local.Port.Dual.RingWalk
