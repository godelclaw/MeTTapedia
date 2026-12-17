import Mettapedia.Combinatorics.WitnessRigidity.TriadLimited

/-!
# One independent vertical column for each surviving local equation
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}
variable {I Z : Type*} [AddCommGroup Z] [Module F Z]

theorem orthogonal {x : X} {f : Four X} (h : Quadratic q)
    (p : ∀ y, f.mem y → polar q x y = 0) :
    polar q x f.v = 0 ∧ polar q x f.w = 0 ∧ polar q x f.s = 0 ∧ polar q x f.r = 0 := by
  obtain ⟨u,t,v,w⟩ := f.differences h x
    (fun y e => (p y e).trans (p _ (.inl rfl)).symm)
  exact ⟨u,v,w.trans (p _ (.inl rfl)),t⟩

theorem rows {f g : Four X} (h : Quadratic q)
    (p : ∀ x, f.mem x → ∀ y, g.mem y → polar q x y = 0)
    (x : X) (hx : x = f.v ∨ x = f.w) :
    polar q x g.v = 0 ∧ polar q x g.w = 0 ∧ polar q x g.s = 0 ∧ polar q x g.r = 0 := by
  apply orthogonal h
  intro y hy
  have t := orthogonal (f := f) (x := y) h (fun u hu => (symmetric _ _).trans (p u hu y hy))
  rw [symmetric]
  rcases hx with rfl|rfl
  · exact t.1
  exact t.2.1

theorem separate [Fintype I] [Module.Finite F Z] (h : Quadratic q)
    (base : q 0 = 0) (up : Z →ₗ[F] X) (f : I → Four X)
    (vert : ∀ i, ∃ a b, up a = (f i).s ∧ up b = (f i).r)
    (ok : ∀ i x, (f i).mem x → q x = 0)
    (off : ∀ i j, i ≠ j → ∀ x, (f i).mem x → ∀ y, (f j).mem y → polar q x y = 0)
    (live : ∀ i, q (f i).v ≠ 0) : Fintype.card I ≤ finrank F Z := by
  classical
  have choose (i : I) : ∃ (x : X) (v : Z), (x = (f i).v ∨ x = (f i).w) ∧
      (up v = (f i).s ∨ up v = (f i).r) ∧ polar q x (up v) ≠ 0 := by
    obtain ⟨s,r,a,b⟩ := vert i
    by_cases ne : polar q (f i).v (up s) ≠ 0
    · exact ⟨_,_,.inl rfl,.inl a,ne⟩
    refine ⟨(f i).w,r,.inr rfl,.inr b,fun e => live i ?_⟩
    rw [(f i).value h base (ok i),← a,← b,not_not.mp ne,symmetric (up r),e,neg_zero,zero_add]
  choose x v kind side hit using choose
  have li : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w t i
    have e := congrArg (h.lin (x i) ∘ₗ up) t
    rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ i),map_smul] at e
    · exact (smul_eq_zero_iff_left (hit i)).mp e
    intro j _ ne
    obtain ⟨_,_,a,b⟩ := rows h (off i j ne.symm) _ (kind i)
    rw [map_smul,LinearMap.comp_apply,Quadratic.lin_apply]
    rcases side j with u|u <;> rw [u] <;> simp [a,b]
  exact li.fintype_card_le_finrank

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
