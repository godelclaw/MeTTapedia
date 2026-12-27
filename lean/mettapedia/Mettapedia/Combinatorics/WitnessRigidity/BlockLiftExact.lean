import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftRead

/-!
# An equivalence of bounded partition costs for every outer Boolean function
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def Weighted (F : (U → Bool) → Prop) (k n : ℕ) :=
  ∃ (m : ℕ) (C : Fin m → U → Option Bool), DisjointCover F C ∧ price C k ≤ n

omit [DecidableEq U] in
theorem relabel {F : (U → Bool) → Prop} {B : Type*} [Fintype B]
    {C : B → U → Option Bool} (h : DisjointCover F C) {k n : ℕ} (a : price C k ≤ n) :
    Weighted F k n := by
  let e := (Fintype.equivFin B).symm
  refine ⟨_,C ∘ e,⟨?_,?_⟩,?_⟩
  · intro y
    rw [h.1]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨e.symm b,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hb⟩
    rintro ⟨b,hb⟩
    exact ⟨e b,hb⟩
  · exact fun y i j hi hj => e.injective (h.2 y _ _ hi hj)
  have p := Equiv.sum_comp e (fun b => ∏ u, fee k (C b u))
  exact le_trans p.le a

def sample (z : U → V) (y : U → Bool) : Input (U × V) Unit :=
  fun i _ => if i.2 = z i.1 then y i.1 else true

omit [Fintype U] [DecidableEq U] in
theorem sample_blocks (z : U → V) (y : U → Bool) : blocks (sample z y) = y := by
  funext u
  cases h : y u <;> simp [blocks,sample,h]

theorem reverse [Nonempty V] {F : (U → Bool) → Prop} {n : ℕ}
    (h : Count (fun x : Input (U × V) Unit => F (blocks x)) True n) :
    Weighted F (Fintype.card V) n := by
  obtain ⟨L,c,p⟩ := h
  let A : Sides (Fin n) U V := fun j u v b => L j (u,v) (fun _ => b)
  have e (z : U → V) (j : Fin n) (y : U → Bool) :
      InBox A z j y ↔ On L j (sample z y) := by
    exact ⟨fun a i => a i.1 i.2,fun b u v => b (u,v)⟩
  have g : Sections F A := by
    constructor
    · intro z y
      have a := c.right (sample z y) (live_all _)
      simpa only [sample_blocks,e,mem_univ,true_and] using a
    intro z y i j a b
    exact (p trivial).unique _ (live_all _) i (mem_univ _) j (mem_univ _)
      ((e z i y).mp a) ((e z j y).mp b)
  obtain ⟨z,hz,d⟩ := extract g
  rw [Fintype.card_fin] at d
  exact relabel hz d

omit [DecidableEq V] in
theorem exact_iff [LinearOrder V] [Nonempty V] (F : (U → Bool) → Prop) (n : ℕ) :
    (∃ d ≤ n, Count (fun x : Input (U × V) Unit => F (blocks x)) True d) ↔
    Weighted F (Fintype.card V) n := by
  constructor
  · rintro ⟨d,a,h⟩
    obtain ⟨m,C,hC,e⟩ := reverse h
    exact ⟨m,C,hC,e.trans a⟩
  rintro ⟨m,C,g,e⟩
  exact ⟨_,e,realize g⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
