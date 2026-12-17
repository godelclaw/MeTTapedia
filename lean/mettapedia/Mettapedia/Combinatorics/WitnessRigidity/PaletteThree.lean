import Mettapedia.Combinatorics.WitnessRigidity.PaletteRows

/-!
# The first three lengths and a binary reduction at every length
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type} {Y : Type*} [AddCommGroup Y] [Module F Y]

theorem one : Floor Y 1 2 := by
  intro I _ e P h s
  classical
  obtain ⟨S⟩ := barycentric h s e.ge
  have f : (changes P).Finite := finite_image (fun x => P x-P 0)
  have := S.free f
  apply le_trans _ (changes_count P)
  omega

theorem two : Floor Y 2 4 := by
  intro I _ e P h s
  classical
  by_contra! n
  have u : Floor Y (Fintype.card I - 1) 2 := by rw [e]; exact one
  have b := small_blocks u h s n
  obtain ⟨S⟩ := barycentric h s e.ge
  have f : (changes P).Finite := finite_image (fun x => P x-P 0)
  have k := S.free f
  have l := changes_count P
  have v : Varies (changes P) (S.r 0) := ⟨_,S.mem 0,_,S.mem 1,by simp [S.vertex]⟩
  obtain ⟨x,g,t⟩ := b _ (S.affine 0) v (-1)
  have z : (changes P \ Set.range S.x).ncard = 0 := by omega
  have a : x ∈ Set.range S.x := by
    by_contra d
    have mem : x ∈ changes P \ Set.range S.x := ⟨g,d⟩
    rw [(Set.ncard_eq_zero f.sdiff).mp z] at mem
    exact mem
  obtain ⟨i,rfl⟩ := a
  rw [S.vertex] at t
  split at t <;> revert t <;> decide

theorem eight [Fintype I] (m : 3 ≤ Fintype.card I)
    {P : Input I → Y} (h : Quadratic P) (s : Separating P) (b : Blocks (changes P)) :
    8 ≤ (P '' legal I).ncard := by
  classical
  obtain ⟨S⟩ := barycentric h s m
  have f : (changes P).Finite := finite_image (fun x => P x-P 0)
  exact (geometry f b (wide_of_blocks m h s b) S).trans (changes_count P)

/-- Three legal sites require at least eight output values. -/
theorem three : Floor Y 3 8 := by
  intro I _ e P h s
  by_contra! n
  have u : Floor Y (Fintype.card I - 1) 4 := by rw [e]; exact two
  exact n.not_ge (eight e.ge h s (small_blocks u h s n))

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
