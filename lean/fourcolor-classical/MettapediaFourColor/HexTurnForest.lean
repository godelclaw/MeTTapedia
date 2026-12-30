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

def Rooted (k : I → Fin 3) := ∀ i, k i = 0 ∨ k i = 2

section
variable [DecidableEq A]

def pool (w : I → Fin 3 → A) (i : I) := univ.image (w i)

private theorem unequal {e : I} (h : Room s (pool w)) (he : e ∈ s) :
    ∃ r : Fin 3, (r = 0 ∨ r = 2) ∧ w e r ≠ w e (step r) := by
  by_cases a : w e 0 = w e 1
  · by_cases b : w e 2 = w e 0
    · have h' := h {e} (singleton_subset_iff.mpr he) (singleton_nonempty e)
      have eq : pool w e = {w e 0} := by
        ext u
        simp only [pool, mem_image,mem_univ,true_and,mem_singleton]
        refine ⟨?_,fun u => ⟨0,u.symm⟩⟩
        rintro ⟨i,rfl⟩
        fin_cases i
        · rfl
        · exact a.symm
        exact b
      simp [eq] at h'
    exact ⟨2,.inr rfl,b⟩
  exact ⟨0,.inl rfl,a⟩

theorem Room.rooted (h : Room s (pool w)) :
    ∃ k, Rooted k ∧ Free s w k := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨fun _ => 0,fun _ => .inl rfl,fun _ => ⟨fun _ => 0,by simp⟩⟩
    obtain ⟨e,he,hc⟩ := h.contract hs
    obtain ⟨r,rr,ab⟩ := unequal h he
    let a := w e r
    let b := w e (step r)
    let p := identify a b
    have mem (j) : w e j ∈ pool w e := mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have sc : Room (s.erase e) (pool (fun i => p ∘ w i)) := by
      have eq : pool (fun i => p ∘ w i) = fun i => (pool w i).image p := by
        funext i
        simp only [pool,image_image,Function.comp_def]
      rw [eq]
      exact hc _ (mem _) _ (mem _) ab
    obtain ⟨k,rt,g⟩ := ih _ (erase_ssubset he) sc
    refine ⟨fun i => if i = e then r else k i,?_,?_⟩
    · intro i
      dsimp only
      split <;> first | exact rr | exact rt i
    intro d
    let t (x : A) : F2 := if x = a then d e else 0
    obtain ⟨f,eq⟩ := g (fun i => d i + eval w t i (k i))
    refine ⟨fun x => f (p x) + t x,?_⟩
    intro i hi
    by_cases ie : i = e
    · subst i
      simp [eval,gap,t,p,identify,a,b,ab.symm,add_comm,add_left_comm]
    have pull : eval w (fun x => f (p x) + t x) i (k i) =
        eval (fun j => p ∘ w j) f i (k i) + eval w t i (k i) := by
      simp only [eval,gap,Function.comp_apply]
      abel
    simp only [ite_eq_right ie, pull, eq _ (mem_erase.mpr ⟨ie,hi⟩),
      add_assoc,zmod2_add_self,add_zero]

theorem Room.free (h : Room s (pool w)) :
    ∃ k, Free s w k := by
  obtain ⟨k,_,g⟩ := h.rooted
  exact ⟨k,g⟩
end
end
end FourColor.HexTurn
