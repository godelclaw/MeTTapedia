import Mettapedia.Combinatorics.WitnessRigidity.SelectorInputs

/-!
# Necessary controls for the selector product

If the inputs of a whole component remain free, its four choices give
the same branch key. Its output bit disagrees with every constant and
every signed copy on that branch. Each component therefore requires
at least one control, and independent choices realize exponentially
many keys.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

namespace Selector

variable {J : Type*} [Fintype J] [DecidableEq J] {T : Finset (J × Fin 6)}

def pattern (a : Fin 4) (k : Fin 6) : F :=
  if k = 0 then (if a.val < 2 then 1 else 0)
  else if k = 5 then (if a.val % 2 = 1 then 1 else 0)
  else if k.val = a.val + 1 then 1 else 0

def word (f : J → Fin 4) : Finset (J × Fin 6) :=
  univ.filter fun p => pattern (f p.1) p.2 = 1

theorem read (f : J → Fin 4) (j : J) (k : Fin 6) : row (word f) j k = pattern (f j) k := by
  simp only [row,bit,word,mem_filter,mem_univ,true_and]
  exact (show ∀ a k, (if pattern a k = 1 then (1:F) else 0) = pattern a k by decide) _ _

theorem valid (f : J → Fin 4) : word f ∈ code J := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · funext j
    rw [check]
    simp only [read]
    exact (show ∀ a, (pattern a 1 + pattern a 2 - pattern a 0,
      pattern a 0 + pattern a 3 + pattern a 4) = ((0:F),(1:F)) by decide) _
  intro j
  simp only [read]
  exact (show ∀ a, pattern a 5 = pattern a 2 + pattern a 4 by decide) _

theorem key_eq {x y : Finset (J × Fin 6)} (t : T ⊆ inputs J)
    (hx : x ∈ code J) (hy : y ∈ code J) :
    key col (inputs J) T x = key col (inputs J) T y ↔
      x ∩ (inputs J \ T) = y ∩ (inputs J \ T) := by
  refine ⟨fun h => congrArg Prod.fst h,?_⟩
  intro g
  refine Prod.ext g ?_
  have eq (z) (hz : z ∈ code J) :
      total col (z ∩ (inputs J \ T)) + total col (z ∩ T) = target J :=
    (decompose t col z).symm.trans ((checks z).trans (mem_filter.mp hz).2.1)
  have e := (eq x hx).trans (eq y hy).symm
  rw [g] at e
  exact add_left_cancel e

theorem need (h : Reduced (code J) (inputs J) T col) (j : J) :
    ∃ k, (j,k) ∈ inputs J \ T := by
  by_contra! no
  let f (a : Fin 4) (u : J) : Fin 4 := if u = j then a else 0
  let b := key col (inputs J) T (word (f 0))
  have in_one (a) : word (f a) ∈ branch (code J) col (inputs J) T b := by
    refine mem_filter.mpr ⟨valid _,(key_eq h.free (valid _) (valid (f 0))).mpr ?_⟩
    ext ⟨u,k⟩
    by_cases g : u = j
    · subst u; simp [no k]
    simp [word,f,g]
  obtain ⟨e,p|⟨⟨u,k⟩,s,p⟩⟩ := h.copies b (j,5)
  · have eq (a) : pattern a 5 = flip e 0 := by
      have r : row (word (f a)) j 5 = flip e 0 := p _ (in_one a)
      simpa [read,f] using r
    exact (show ∀ e, ¬∀ a, pattern a 5 = flip e 0 by decide) e eq
  have eq (a) : pattern a 5 = flip e (pattern (f a u) k) := by
    have r : row (word (f a)) j 5 = flip e (row (word (f a)) u k) := p _ (in_one a)
    simpa [read,f] using r
  by_cases g : u = j
  · subst u
    have n : k ≠ 5 := (mem_filter.mp (h.free s)).2
    exact (show ∀ e k, k ≠ 5 → ¬∀ a, pattern a 5 = flip e (pattern a k) by decide)
      e k n (by simpa [f] using eq)
  have r := (eq 0).trans (by simpa [f,g] using (eq 1).symm)
  exact (show pattern 0 5 ≠ pattern 1 5 by decide) r

theorem enough (h : Reduced (code J) (inputs J) T col) :
    Fintype.card J ≤ (inputs J \ T).card := by
  choose k hk using need h
  have eq : (univ : Finset J) ⊆ (inputs J \ T).image Prod.fst :=
    fun j _ => mem_image.mpr ⟨_,hk j,rfl⟩
  simpa only [card_univ] using (card_le_card eq).trans card_image_le

theorem many (h : Reduced (code J) (inputs J) T col) :
    2^Fintype.card J ≤ ((code J).image (key col (inputs J) T)).card := by
  choose k hk using need h
  have varies (j : J) : ∃ a b, pattern a (k j) ≠ pattern b (k j) :=
    (show ∀ t, t ≠ 5 → ∃ a b, pattern a t ≠ pattern b t by decide)
      _ (mem_filter.mp (mem_sdiff.mp (hk j)).1).2
  choose a b ab using varies
  let f (z : Finset J) (j : J) := if j ∈ z then a j else b j
  let w (z : Finset J) := key col (inputs J) T (word (f z))
  have inj : Function.Injective w := by
    intro x y he
    have eq := (key_eq h.free (valid (f x)) (valid (f y))).mp he
    ext j
    have g : pattern (f x j) (k j) = pattern (f y j) (k j) := by
      rw [← read,← read]
      have m (z) : row z j (k j) = row (z ∩ (inputs J \ T)) j (k j) := by
        simp [row,bit,hk j]
      exact (m _).trans ((congrArg (fun z => row z j (k j)) eq).trans (m _).symm)
    by_cases px : j ∈ x <;> by_cases py : j ∈ y <;> simp [px,py,f] at g ⊢
    · exact ab j g
    exact ab j g.symm
  have sub : univ.image w ⊆ (code J).image (key col (inputs J) T) := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (valid _)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_finset] using card_le_card sub

end Selector

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
