import Mettapedia.Combinatorics.WitnessRigidity.ChordPersistent

/-!
# A scalar restriction on the mixed coefficients of any minimum-rank separator
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem Blind.inactive (h : Blind μ B) (p : Test d 0 B) (t : I → F) (s : bright t)
    (i : I) : height μ 0 B t i = 0 := by
  by_contra n
  let v := height μ 0 B t
  have m : i ∈ active v := mem_filter.mpr ⟨mem_univ _,n⟩
  have w : slope (row μ B) t v i (unit i) ≠ 0 := by rw [h.own_slope]; exact n
  obtain ⟨j,_,_,y,r⟩ :=
    (h.full p).isolate (seen _ _ s) (h.paired p t s) m (unit i) w
  have link (x : I → F) (hx : x ∈ ({y,y+unit i} : Finset (I → F))) :
      Link (D 0 B (word t x)) i j := by
    obtain ⟨g,f⟩ := r x (by simpa only [mem_insert,mem_singleton] using hx)
    simp_rw [← h.affine] at g f
    have e : D 0 B (word t x) i ≠ 0 := fun q =>
      n (by rw [← h.height_eq 0 t x i,q,map_zero])
    have u := p.pattern (sign_word s x)
    obtain ⟨k,a⟩ := u.match_of_both i e (fun q => g (by rw [q,map_zero]))
    have mk : k ∈ active v := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change height μ 0 B t k ≠ 0
      obtain ⟨c,nz,q⟩ := a.rel
      rw [← h.height_eq 0 t x k,q,map_smul,h.height_eq,smul_eq_mul]
      exact mul_ne_zero nz n
    have eq := f k mk a.diff (congrArg μ (u.same a).symm)
    exact eq ▸ a
  exact two_links p (sign_word s y) (h.vertical i)
    (by rw [h.height_eq];exact n) (link y (by simp))
    (by rw [← word_shift];exact link _ (by simp))

theorem Blind.mixed (h : Blind μ B) (p : Test d 0 B) (i j : I) :
    μ (crossTerm B (horizontal i) (upright j)) = 0 := by
  let t : I → F := fun _ => 1
  let t' := Function.update t i (-1)
  have a : bright t := fun _ => one_ne_zero
  have a' : bright t' := by
    intro k
    by_cases b : k = i <;> simp [t',b,t]
  have e : base t' = Turn.flip (base t) i := by
    ext k <;> by_cases b : k = i <;> simp [base,t',Turn.flip,ray,b,t,twice]
  have u := h.inactive p t' a' j
  rw [height,e,turn_D,map_add] at u
  have m := h.inactive p t a j
  rw [height] at m
  rw [m,zero_add,R,ray_base,show t i = 1 from rfl,one_smul] at u
  exact u

end Mettapedia.Combinatorics.WitnessRigidity.Chord
