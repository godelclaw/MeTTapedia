import MettapediaFourColor.LocalPortProlong
import MettapediaFourColor.LocalPortLayout

/-!
# Numbering a wheel from its sector lengths

At the first seam start counting from zero. A petal of degree d
advances d − 4 steps. Assign a seam to the petal that begins there.
This gives a bijection even when several lengths are one.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
namespace Row

def count (u : Index n → ℕ) (r : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => i.val < r), u i

structure Fits (u : Index n → ℕ) (k : ℕ) : Prop where
  pos : ∀ i, 0 < u i
  sum : ∑ i, u i = k

variable {u : Index n → ℕ}

theorem first (u : Index n → ℕ) : count u 0 = 0 := by simp [count]

theorem next (u : Index n → ℕ) (i : Index n) : count u (i.val+1) = count u i.val + u i := by
  have eq : Finset.univ.filter (fun j : Index n => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert, Fin.ext_iff]
    omega
  unfold count
  rw [eq,Finset.sum_insert (by simp),add_comm]

theorem mono (u : Index n → ℕ) : Monotone (count u) :=
  fun _ _ h => Finset.sum_le_sum_of_subset
    (Finset.monotone_filter_right _ (fun _ _ lt => lt_of_lt_of_le lt h))

omit [NeZero k] in
theorem Fits.full (f : Fits u k) : count u (n+5) = k := by
  have all : Finset.univ.filter (fun i : Index n => i.val < n+5) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [count,all,f.sum]

omit [NeZero k] in
theorem Fits.room (f : Fits u k) (i : Index n) : count u i.val + u i ≤ k := by
  rw [← next,← f.full]
  exact mono _ i.isLt

def shell (u : Index n → ℕ) (k : ℕ) [NeZero k] : Layout n k :=
  ⟨u,fun i => (count u i.val : Fin k)⟩

abbrev Cell (u : Index n → ℕ) := Σ i, Fin (u i)

def place (f : Fits u k) (z : Cell u) : Fin k :=
  ⟨count u z.1.val + z.2.val, lt_of_lt_of_le (Nat.add_lt_add_left z.2.isLt _) (f.room _)⟩

variable (f : Fits u k)
omit [NeZero k] in
theorem before {i j : Index n} (h : i < j) : count u i.val + u i ≤ count u j.val := by
  rw [← next]
  exact mono _ h

omit [NeZero k] in
theorem left_of {x y : Cell u} (h : x.1 < y.1) : place f x < place f y := by
  change count u _ + x.2.val < count u _ + y.2.val
  exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) ((before h).trans (Nat.le_add_right _ _))

omit [NeZero k] in
theorem bij : Function.Bijective (place f) := by
  have inj : Function.Injective (place f) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have ij : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((left_of f (x := ⟨i,x⟩) (y := ⟨j,y⟩) h).ne e)
      · exact h
      exact False.elim ((left_of f (x := ⟨j,y⟩) (y := ⟨i,x⟩) h).ne e.symm)
    subst j
    have same := congrArg Fin.val e
    exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel same))
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩
  simp only [Cell,Fintype.card_sigma,Fintype.card_fin,f.sum]

theorem slot (i : Index n) (r : ℕ) :
    (shell u k).slot i r = ((count u i.val + r : ℕ) : Fin k) := (Nat.cast_add _ _).symm

theorem read (z : Cell u) : (shell u k).slot z.1 z.2.val = place f z := by
  rw [slot]
  exact Fin.ext (Nat.mod_eq_of_lt (place f z).isLt)

include f in
theorem ordered : (shell u k).Ordered := by
  have len : n + 5 ≤ k := by
    rw [← f.sum]
    simpa [Index] using Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ => 1) (g := u) (fun i _ => f.pos i)
  refine ⟨?_,f.pos,?_,?_⟩
  · intro j e
    have h : (1 : Fin k) + 1 = 0 := add_left_cancel (a := j) (by rwa [← add_assoc,add_zero])
    have v := congrArg Fin.val h
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega),Fin.val_zero] at v
    omega
  · intro i
    change (shell u k).slot i (u i) = ((count u (i+1).val) : Fin k)
    rw [slot,← next,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    by_cases h : i.val + 1 < n + 5
    · rw [Nat.mod_eq_of_lt h]
    rw [show i.val + 1 = n + 5 by omega,Nat.mod_self,f.full,first]
    simp
  have form : (shell u k).place = fun z : Cell u => place f z + 1 := by
    funext z
    exact ((shell u k).step z.1 z.2.val).trans (congrArg (· + 1) (read f z))
  rw [form]
  exact (Equiv.addRight (1 : Fin k)).bijective.comp (bij f)

end Row
end
end FourColor.Augment.Local.Port.Wheel
