import Mettapedia.Combinatorics.WitnessRigidity.TurnSharp

/-!
# Detecting parallel affine forms by parity on ternary hyperplanes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I V : Type*} [AddCommGroup V] [Module F V]

theorem reflexive {W : Type*} [AddCommGroup W] [Module F W] (x : W) :
    along x x := ⟨1,one_ne_zero,by simp⟩

abbrev Form (V : Type*) [AddCommGroup V] [Module F V] := V →ₗ[F] F

variable {p q : Form V}

theorem shift (hp : p ≠ 0) (hq : q ≠ 0) (n : ¬along q p) (a : F) :
    ∃ z : LinearMap.ker p, q z = a := by
  have hn : q.comp (LinearMap.ker p).subtype ≠ 0 := by
    intro h
    obtain ⟨x,e⟩ := LinearMap.surjective_iff_ne_zero.mpr hp 1
    have eq : q = q x • p := by
      ext y
      have m : y - p y • x ∈ LinearMap.ker p := by simp [e]
      have g : q (y - p y • x) = 0 := LinearMap.congr_fun h ⟨_,m⟩
      simp only [map_sub,map_smul,smul_eq_mul] at g
      simpa [mul_comm] using sub_eq_zero.mp g
    apply n
    exact ⟨_,fun z => hq (eq.trans (by rw [z,zero_smul])),eq⟩
  exact LinearMap.surjective_iff_ne_zero.mpr hn a

def hit (a x : F) : ZMod 2 := if x = a then 1 else 0

variable [Fintype V]

theorem parallel_sum (h : along q p) (b a : F) (x : V) :
    ∑ z : LinearMap.ker p, hit a (b + q (x + z)) = hit a (b + q x) := by
  have eq (z : LinearMap.ker p) : q (x + z) = q x := by
    obtain ⟨t,_,rfl⟩ := h
    simp [map_add,show p z = 0 from z.property]
  simp_rw [eq]
  rw [sum_const,card_univ,nsmul_eq_mul,Module.card_eq_pow_finrank (K := F),
    ZMod.card,Nat.cast_pow,show (↑(3:ℕ) : ZMod 2) = 1 by decide,one_pow,one_mul]

theorem transverse_sum (hp : p ≠ 0) (hq : q ≠ 0) (n : ¬along q p) (b a : F) (x y : V) :
    ∑ z : LinearMap.ker p, hit a (b + q (x + z)) =
    ∑ z : LinearMap.ker p, hit a (b + q (y + z)) := by
  obtain ⟨w,e⟩ := shift hp hq n (q x - q y)
  apply Fintype.sum_equiv (Equiv.addRight w)
  intro z
  simp only [Equiv.coe_addRight,Submodule.coe_add,map_add,e]
  congr 1
  abel

variable {S : Finset I} {r : I → Form V} {b : I → F} {i j : I}

structure Paired (S : Finset I) (r : I → Form V) (b : I → F) : Prop where
  live : ∀ i ∈ S, r i ≠ 0
  even : ∀ a : F, a ≠ 0 → ∀ x : V, ∑ k ∈ S, hit a (b k + r k x) = 0

theorem Paired.cancel (h : Paired S r b) (hi : i ∈ S) {a : F} (nz : a ≠ 0)
    (x y : V) (same : ∀ k ∈ S, k ≠ i → along (r k) (r i) →
      hit a (b k + r k x) = hit a (b k + r k y)) :
    hit a (b i + r i x) = hit a (b i + r i y) := by
  let f (w : V) (k : I) := ∑ z : LinearMap.ker (r i), hit a (b k + r k (w + z))
  have allzero (w : V) : ∑ k ∈ S, f w k = 0 := by
    unfold f
    rw [sum_comm]
    simp_rw [h.even a nz,sum_const_zero]
  have e : ∑ k ∈ S.erase i, f x k = ∑ k ∈ S.erase i, f y k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨n,m⟩ := mem_erase.mp hk
    by_cases u : along (r k) (r i)
    · exact (parallel_sum u _ _ _).trans ((same k m n u).trans (parallel_sum u _ _ _).symm)
    exact transverse_sum (h.live i hi) (h.live k m) u _ _ _ _
  have g : f x i = f y i := by
    apply add_left_cancel (a := ∑ k ∈ S.erase i, f x k)
    rw [sum_erase_add _ _ hi,e,sum_erase_add _ _ hi,allzero,allzero]
  exact (parallel_sum (reflexive (r i)) _ _ _).symm.trans
    (g.trans (parallel_sum (reflexive (r i)) _ _ _))

theorem Paired.partner (h : Paired S r b) (hi : i ∈ S) :
    ∃ j ∈ S, j ≠ i ∧ along (r j) (r i) := by
  by_contra! n
  have s := LinearMap.surjective_iff_ne_zero.mpr (h.live i hi)
  obtain ⟨x,hx⟩ := s (1 - b i)
  obtain ⟨y,hy⟩ := s (0 - b i)
  have e := h.cancel hi one_ne_zero x y (fun k m d p => (n k m d p).elim)
  simp [hit,hx,hy] at e

theorem Paired.agree_at (h : Paired S r b) (hi : i ∈ S)
    (u : ∀ k ∈ S, k ≠ i → along (r k) (r i) → k = j) (p : along (r j) (r i))
    (x : V) (nz : b i + r i x ≠ 0) : b j + r j x = b i + r i x := by
  by_contra n
  obtain ⟨t,t0,eq⟩ := p
  let a := b i + r i x
  obtain ⟨c,nc,d⟩ :=
    (by decide : ∀ a b t : F, t ≠ 0 → ∃ c : F, c ≠ 0 ∧ b + t*c ≠ a) a (b j + r j x) t t0
  obtain ⟨y,hy⟩ := LinearMap.surjective_iff_ne_zero.mpr (h.live i hi) c
  have e := h.cancel hi nz x (x+y) (by
    intro k m z g
    obtain rfl := u k m z g
    have e : r k y = t*c := by rw [eq,LinearMap.smul_apply,hy,smul_eq_mul]
    unfold a at d
    simp [hit,map_add,e,← add_assoc,n,d])
  simp [hit,map_add,hy,← add_assoc,nc] at e

theorem Paired.agree (h : Paired S r b) (hi : i ∈ S) (hj : j ∈ S)
    (u : ∀ k ∈ S, k ≠ i → along (r k) (r i) → k = j) (p : along (r j) (r i)) :
    b j = b i ∧ r j = r i := by
  have e (x : V) : b j + r j x = b i + r i x := by
    by_cases nz : b i + r i x ≠ 0
    · exact h.agree_at hi u p x nz
    by_cases m : b j + r j x ≠ 0
    · refine (h.agree_at hj ?_ p.symm x m).symm
      intro k a z g
      by_contra v
      exact z (u k a v (g.trans p))
    simp_all only [ne_eq,not_not]
  have z : b j = b i := by simpa using e 0
  exact ⟨z,LinearMap.ext (fun x => add_left_cancel (z ▸ e x : b i + r j x = b i + r i x))⟩

end Mettapedia.Combinatorics.WitnessRigidity.Chord
