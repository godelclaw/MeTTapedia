import Mettapedia.Combinatorics.WitnessRigidity.PeirceSingular

/-!
# Counting squares and nonsingular multipliers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

theorem Identity.separate (a : Identity P S e) {u v : K}
    (b : Singular P S ((u-v) • e)) : u = v := by
  obtain ⟨z,i,n,j⟩ := b
  rw [map_smul,LinearMap.smul_apply,a.2 _ i] at j
  exact sub_eq_zero.mp ((smul_eq_zero.mp j).resolve_right n)

variable [Fintype V]
def bad (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) :=
  (points S).filter (Singular P S)

def good (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) :=
  (points S).filter (fun x => ¬Singular P S x)

theorem Laws.singular_count [Fintype K] (h : Laws P) (c : Closed P S) (w : Whole P S)
    (a : Identity P S e) : Fintype.card K * #(bad P S) ≤ #(points S) := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun p : K × V => p.1 • e + p.2)
  · rintro ⟨u,x⟩ i
    exact mem_points.mpr (S.add_mem (S.smul_mem u a.1)
      (mem_points.mp (mem_filter.mp (mem_product.mp i).2).1))
  rintro ⟨u,x⟩ i ⟨v,y⟩ j t
  obtain ⟨bx,nx⟩ := mem_filter.mp (mem_product.mp i).2
  obtain ⟨byy,ny⟩ := mem_filter.mp (mem_product.mp j).2
  change u • e + x = v • e + y at t
  have eq : (u-v) • e = y-x := by
    rw [sub_smul]
    linear_combination (norm := abel) t
  have r : u = v := a.separate (by
    rw [eq]
    exact h.singular_sub c w (mem_points.mp byy) (mem_points.mp bx) ny nx)
  subst v
  exact Prod.ext rfl (add_left_cancel t)

theorem Laws.roots (h : Laws P) (c : Closed P S) (w : Whole P S)
    (a : x ∈ S) (b : y ∈ S) (r : ¬Singular P S x) (t : P x x = P y y)
    [NeZero (2 : K)] : y = x ∨ y = -x := by
  by_contra! p
  have u : P (x-y) (x+y) = 0 := by
    simp only [map_sub,map_add,LinearMap.sub_apply,h.swap y x,t]
    abel
  have q : x+y ≠ 0 := fun l => p.2 (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact l))
  have s : Singular P S (x-y) := ⟨_,S.add_mem a b,q,u⟩
  have z : Singular P S (-(x+y)) :=
    ⟨_,S.sub_mem a b,sub_ne_zero.mpr (Ne.symm p.1),by rw [map_neg,LinearMap.neg_apply,h.swap,u,neg_zero]⟩
  have g := h.singular_sub c w (S.sub_mem a b) (S.neg_mem (S.add_mem a b)) s z
  rw [show x-y - -(x+y) = (2:K) • x by rw [two_smul];abel] at g
  obtain ⟨v,k,m,l⟩ := g
  rw [map_smul,LinearMap.smul_apply] at l
  exact r ⟨_,k,m,(smul_eq_zero.mp l).resolve_left two_ne_zero⟩

theorem Laws.square_count (h : Laws P) (c : Closed P S) (w : Whole P S)
    [NeZero (2 : K)] (a : Identity P S e) (n : e ≠ 0) :
    #(good P S) + 2 ≤ 2 * #((points S).image fun x => P x x) := by
  let f (z : V) := P z z
  have u : #(good P S) ≤ #((good P S).image f) * 2 := by
    have t := sum_card_fiberwise_eq_card_filter (good P S) ((good P S).image f) f
    rw [filter_true_of_mem (fun v i => mem_image_of_mem f i)] at t
    rw [← t,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro b i
    obtain ⟨v,j,rfl⟩ := mem_image.mp i
    obtain ⟨k,l⟩ := mem_filter.mp j
    have sub : ((good P S).filter fun z => f z = f v) ⊆ {v,-v} := by
      intro z m
      obtain ⟨d,g⟩ := mem_filter.mp m
      rw [mem_insert,mem_singleton]
      exact h.roots c w (mem_points.mp k) (mem_points.mp (mem_filter.mp d).1) l g.symm
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have sub : insert 0 ((good P S).image f) ⊆ (points S).image f := by
    intro z m
    rcases mem_insert.mp m with rfl|g
    · exact mem_image.mpr ⟨0,mem_points.mpr S.zero_mem,by simp [f]⟩
    exact image_mono f (filter_subset _ _) g
  have abs : 0 ∉ (good P S).image f := by
    intro l
    obtain ⟨x,i,j⟩ := mem_image.mp l
    obtain ⟨k,r⟩ := mem_filter.mp i
    by_cases q : x = 0
    · exact r ⟨e,a.1,n,by simp [q]⟩
    exact r ⟨x,mem_points.mp k,q,j⟩
  have b := card_le_card sub
  rw [card_insert_of_notMem abs] at b
  change _ ≤ 2 * #((points S).image f)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
