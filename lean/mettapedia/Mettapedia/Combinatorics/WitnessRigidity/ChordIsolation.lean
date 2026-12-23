import Mettapedia.Combinatorics.WitnessRigidity.ChordRank

/-!
# Prescribing values on the active directions and excluding other partners
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I V : Type*} [AddCommGroup V] [Module F V]

variable {S : Finset I} {r : I → Form V} {b : I → F} {i j : I}
variable {J : Type*} [Fintype J] {u : J → Form V} {tag : J → I}

def Listed (u : J → Form V) (tag : J → I) (S : Finset I) (r : I → Form V) :=
  ∀ i ∈ S, ∃ l, tag l = i ∧ along (r i) (u l)

theorem Full.only (h : Full u) (l : Listed u tag S r)
    (hi : i ∈ S) (hj : j ∈ S) (n : j ≠ i) (p : along (r j) (r i))
    (k : I) (hk : k ∈ S) (d : k ≠ i) (q : along (r k) (r i)) : k = j := by
  obtain ⟨x,ex,ax⟩ := l i hi
  obtain ⟨y,ey,ay⟩ := l j hj
  obtain ⟨z,ez,az⟩ := l k hk
  have a : z ≠ x := fun e => d (ez.symm.trans ((congrArg tag e).trans ex))
  have g : y ≠ x := fun e => n (ey.symm.trans ((congrArg tag e).trans ex))
  have e := h.unique a g (az.symm.trans (q.trans ax)) (ay.symm.trans (p.trans ax))
  exact ez.symm.trans ((congrArg tag e).trans ey)

variable [Fintype V]

theorem Full.equal (h : Full u) (l : Listed u tag S r) (g : Paired S r b)
    (hi : i ∈ S) (hj : j ∈ S) (p : along (r j) (r i)) : b j = b i ∧ r j = r i := by
  by_cases n : j = i
  · subst j; exact ⟨rfl,rfl⟩
  exact g.agree hi hj (h.only l hi hj n p) p

theorem Full.assign (h : Full u) (l : Listed u tag S r) (g : Paired S r b)
    (target : F → Form V → F) : ∃ y : V, ∀ i ∈ S, r i y = target (b i) (r i) := by
  have all (v : directions u) : ∃ a : F, ∀ i ∈ S, along (r i) v.val →
      ∀ y, v.val y = a → r i y = target (b i) (r i) := by
    by_cases m : ∃ i ∈ S, along (r i) v.val
    · obtain ⟨i,hi,e⟩ := m
      obtain ⟨c,n,z⟩ := e
      refine ⟨c⁻¹ * target (b i) (r i),fun j hj p y hy => ?_⟩
      obtain ⟨u₁,u₂⟩ := h.equal l g hi hj (p.trans (along.symm ⟨c,n,z⟩))
      rw [u₁,u₂,z,LinearMap.smul_apply,smul_eq_mul,hy,mul_inv_cancel_left₀ n,z]
    exact ⟨0,fun j hj p => False.elim (m ⟨j,hj,p⟩)⟩
  choose t ht using all
  obtain ⟨y,hy⟩ := h.onto t
  refine ⟨y,fun i hi => ?_⟩
  obtain ⟨k,_,e⟩ := l i hi
  let v : directions u := ⟨representative (u k),mem_image_of_mem _ (mem_univ k)⟩
  exact ht v i hi (e.trans (represents (u k)).symm) y (congrFun hy v)

theorem avoid (a c : F) : ∃ x : F, x ≠ a ∧ x+c ≠ a+a := by revert a c; decide

theorem Full.isolate (h : Full u) (l : Listed u tag S r) (g : Paired S r b)
    (hi : i ∈ S) (v : V) (n : r i v ≠ 0) :
    ∃ j ∈ S, j ≠ i ∧ ∃ y : V, ∀ x ∈ ({y,y+v} : Finset V), b i + r i x ≠ 0 ∧
      ∀ k ∈ S, k ≠ i → b k + r k x = b i + r i x → k = j := by
  obtain ⟨j,hj,d,p⟩ := g.partner hi
  let target (c : F) (q : Form V) :=
    (if along q (r i) then r i v else (avoid (r i v) (q v)).choose) - c
  obtain ⟨y,e⟩ := h.assign l g target
  have own : b i + r i y = r i v := by rw [e i hi]; simp [target,reflexive]
  have next : b i + r i (y+v) = r i v + r i v := by rw [map_add,← add_assoc,own]
  refine ⟨j,hj,d,y,fun x hx => ⟨?_,?_⟩⟩
  · rcases mem_insert.mp hx with rfl|a
    · exact own ▸ n
    rw [mem_singleton.mp a,next,twice]
    exact neg_ne_zero.mpr n
  intro k hk diff eq
  by_cases u : along (r k) (r i)
  · exact h.only l hi hj d p k hk diff u
  have w : b k + r k y = (avoid (r i v) (r k v)).choose := by
    rw [e k hk]
    simp [target,u]
  obtain ⟨a,c⟩ := (avoid (r i v) (r k v)).choose_spec
  rcases mem_insert.mp hx with rfl|m
  · exact (a (w.symm.trans (eq.trans own))).elim
  rw [mem_singleton.mp m,next,map_add,← add_assoc,w] at eq
  exact (c eq).elim

end Mettapedia.Combinatorics.WitnessRigidity.Chord
