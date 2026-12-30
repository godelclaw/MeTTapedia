import MettapediaFourColor.HexTurnTight
import MettapediaFourColor.HexTurnTile

/-!
# One freely prescribable difference per triple
-/
namespace FourColor.HexTurn
open Finset Mettapedia.GraphTheory.FourColor
noncomputable section

variable {I A : Type} {s : Finset I} {w : I → Fin 3 → A}

def step (t : Fin 3) : Fin 3 := t + 1

def gap (r : Fin 3 → F2) (t : Fin 3) := r t + r (step t)

def eval (w : I → Fin 3 → A) (f : A → F2) (i : I) := gap (f ∘ w i)

def Free (s : Finset I) (w : I → Fin 3 → A) (k : I → Fin 3) : Prop :=
  ∀ d : I → F2, ∃ f : A → F2, ∀ i ∈ s, eval w f i (k i) = d i

section
variable [DecidableEq A]

def pool (w : I → Fin 3 → A) (i : I) := univ.image (w i)

private theorem side (r : Fin 3 → A) (a b : A) (m : a ∈ univ.image r)
    (n : b ∈ univ.image r) (ne : a ≠ b) :
    ∃ k, (r k = a ∧ r (step k) = b) ∨ (r k = b ∧ r (step k) = a) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨j,_,rfl⟩ := mem_image.mp n
  have neq : i ≠ j := fun e => ne (by rw [e])
  have : step i = j ∨ step j = i :=
    (by decide : ∀ i j : Fin 3, i ≠ j → step i = j ∨ step j = i) i j neq
  exact this.elim (fun h => ⟨_,.inl ⟨rfl,congrArg r h⟩⟩)
    (fun h => ⟨_,.inr ⟨rfl,congrArg r h⟩⟩)

private theorem distinct {e : I} (h : Room s (pool w)) (he : e ∈ s) :
    ∃ a ∈ pool w e, ∃ b ∈ pool w e, a ≠ b := by
  have hi := h {e} (singleton_subset_iff.mpr he) (singleton_nonempty e)
  apply one_lt_card.mp
  simpa using hi

omit [DecidableEq A] in
private theorem pull (w : I → Fin 3 → A) (f t : A → F2) (p : A → A)
    (i : I) (j : Fin 3) :
    eval w (fun x => f (p x) + t x) i j =
      eval (fun a => p ∘ w a) f i j + eval w t i j := by
  simp only [eval,gap,Function.comp_apply]
  abel

theorem Room.free (h : Room s (pool w)) :
    ∃ k, Free s w k := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨fun _ => 0,fun _ => ⟨fun _ => 0,by simp⟩⟩
    obtain ⟨e,he,hc⟩ := h.contract hs
    obtain ⟨a,ma,b,mb,ab⟩ := distinct h he
    obtain ⟨r,rr⟩ := side (w e) a b ma mb ab
    let p := identify a b
    have sc : Room (s.erase e) (pool (fun i => p ∘ w i)) := by
      have eq : pool (fun i => p ∘ w i) = fun i => (pool w i).image p := by
        funext i
        simp only [pool,image_image,Function.comp_def]
      rw [eq]
      exact hc a ma b mb ab
    obtain ⟨k,g⟩ := ih _ (erase_ssubset he) sc
    refine ⟨fun i => if i = e then r else k i,?_⟩
    intro d
    let t (x : A) : F2 := if x = a then d e else 0
    obtain ⟨f,eq⟩ := g (fun i => d i + eval w t i (k i))
    refine ⟨fun x => f (p x) + t x,?_⟩
    intro i hi
    by_cases ie : i = e
    · subst i
      rcases rr with ⟨u,v⟩|⟨u,v⟩ <;>
        simp [eval,gap,u,v,t,p,identify,ab.symm,add_comm,add_left_comm]
    simp only [ite_eq_right ie, pull, eq _ (mem_erase.mpr ⟨ie,hi⟩),
      add_assoc,zmod2_add_self,add_zero]
end
end
end FourColor.HexTurn
