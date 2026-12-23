import MettapediaFourColor.LocalPortFanFrame

/-!
# Two touching regions along a fan

The main region contains the hub, the first n+3 petals and every
other seam of this path, starting with seam zero. Two petals remain.
For an even path, keep them distinct. For an odd path give both
and the last seam of the path one common colour, temporarily.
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
variable {n : ℕ}
namespace Fan
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}

def tip (n : ℕ) : Index n := ⟨n+3,by omega⟩
def root (n : ℕ) : Index n := ⟨n+4,by omega⟩

theorem advance (i : Index n) (h : i.val < n + 4) : (i+1).val = i.val+1 := by
  rw [Fin.val_add_one]
  split
  next e =>
    rw [e,Fin.val_last] at h
    omega
  rfl

theorem tips (n : ℕ) : tip n + 1 = root n :=
  Fin.ext (advance _ (by simp [tip]))

theorem wrap (n : ℕ) : root n + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add_one]
  simp [root,Fin.last]

def Marked (i : Index n) := i.val ≤ n+3 ∧ i.val % 2 = 0

def body (x : V) (P Y : Index n → V) : Set V :=
  {v | v = x ∨ (∃ i : Index n, i.val < n+3 ∧ v = P i) ∨ ∃ i, Marked i ∧ v = Y i}

def endpiece (P Y : Index n → V) : Set V :=
  {v | v = P (tip n) ∨ ((n+3)%2 = 1 ∧ (v = P (root n) ∨ v = Y (tip n)))}

variable (F : Frame G x P Y)
include F

theorem outside_body {v} (h : v ∈ body x P Y) (off : v ∉ core G x) :
    ∃ i, Marked i ∧ v = Y i := by
  rcases h with e|⟨i,_,e⟩|k
  · exact False.elim (off (.inl e))
  · exact False.elim (off (.inr (e.symm ▸ F.spoke i)))
  exact k

theorem body_patch : Region.Patch G x (body x P Y) := by
  refine ⟨.inl rfl,?_,?_⟩
  · intro v h off
    obtain ⟨i,⟨hi,_⟩,rfl⟩ := outside_body F h off
    by_cases small : i.val < n+3
    · exact ⟨P i,.inr (.inl ⟨i,small,rfl⟩),F.spoke i,(F.link i i).mpr (.inr rfl)⟩
    let j : Index n := ⟨n+2,by omega⟩
    have eq : j+1 = i := Fin.ext ((advance j (by simp [j])).trans (by dsimp [j]; omega))
    exact ⟨P j,.inr (.inl ⟨j,by simp [j],rfl⟩),F.spoke j,(F.link j i).mpr (.inl eq)⟩
  intro v hv ov w hw ow edge
  obtain ⟨i,⟨hi,ei⟩,rfl⟩ := outside_body F hv ov
  obtain ⟨j,⟨hj,ej⟩,rfl⟩ := outside_body F hw ow
  rcases F.consecutive i j edge with e|e
  · have eq := (advance i (by omega)).symm.trans (congrArg Fin.val e)
    omega
  have eq := (advance j (by omega)).symm.trans (congrArg Fin.val e)
  omega

theorem end_patch : Region.Patch G (P (tip n)) (endpiece P Y) := by
  have mem (v) (h : v ∈ endpiece P Y) : v ∈ core G (P (tip n)) := by
    rcases h with rfl|⟨_,rfl|rfl⟩
    · exact .inl rfl
    · exact .inr (by rw [← tips]; exact F.next _)
    exact .inr ((F.link _ _).mpr (.inr rfl))
  exact ⟨.inl rfl,fun v h off => False.elim (off (mem v h)),
    fun v h off => False.elim (off (mem v h))⟩

theorem outside_end {v} (h : v ∈ endpiece P Y) (off : v ∉ core G x) :
    (n+3)%2 = 1 ∧ v = Y (tip n) := by
  rcases h with rfl|⟨o,rfl|rfl⟩
  · exact False.elim (off (.inr (F.spoke _)))
  · exact False.elim (off (.inr (F.spoke _)))
  exact ⟨o,rfl⟩

theorem late {i : Index n} (hi : n + 3 ≤ i.val) : P i ∉ body x P Y := by
  rintro (e|⟨j,hj,e⟩|⟨j,_,e⟩)
  · exact (F.spoke i).ne e.symm
  · exact Nat.not_lt_of_ge hi ((F.petals e).symm ▸ hj)
  exact F.outer j (.inr (e ▸ F.spoke i))

theorem separate : Disjoint (body x P Y) (endpiece P Y) := by
  apply Set.disjoint_left.mpr
  rintro _ m (rfl|⟨odd,rfl|rfl⟩)
  · exact late F (le_refl _) m
  · exact late F (by simp [root]) m
  obtain ⟨i,⟨_,hi⟩,e⟩ := outside_body F m (F.outer (tip n))
  rw [← F.seams e] at hi
  exact Nat.zero_ne_one (hi.symm.trans odd)

theorem joint [Finite V] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (smaller : Region.Supply G) :
    ∃ p, Region.Joint G (body x P Y) (endpiece P Y) p :=
  Region.pair geo con (body_patch F) (end_patch F) (separate F)
    ⟨(x,P 0),F.spoke 0⟩ (.inl rfl) (.inr (.inl ⟨0,by simp,rfl⟩)) smaller

end Fan
end
end FourColor.Augment.Local.Port.Wheel
