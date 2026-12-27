import Mettapedia.Combinatorics.WitnessRigidity.PatternRateCounts

/-!
# Independent composition adds price ranges and multiplies pattern sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

variable {W X P : Type*} {R : W → X → Prop} {r k n m : ℕ} [Fintype W]

variable {V Y Z U : Type*} [Fintype V] [Fintype U]
  {S : V → Y → Prop} {T : U → Z → Prop} {l : ℕ}

/-- Only the image rectangle matters. A pair of rows may be identified
if there is no continuation here distinguishing them. -/
structure Product (R : W → X → Prop) (S : V → Y → Prop) (T : U → Z → Prop) where
  row : W → V → U
  col : X → Y → Z
  test : ∀ a b x y, T (row a b) (col x y) ↔ R a x ∧ S b y

omit [Fintype W] in
theorem rise {w : Fin n → W} {x : Fin n → X} {t : Finset W} {c : Fin n → Fin k}
    (pat : Pattern R t w x (fun i j => c i ≤ c j)) {i j} (h : R (w i) (x j)) :
    (c j).val ≤ (c i).val := by
  by_contra! e
  have eq := pat.2.2.2 i j (Fin.le_def.mpr e.le) h
  exact e.ne (congrArg (fun a => (c a).val) eq)

theorem Product.blocks (f : Product R S T)
    (a : Blocks R univ n (k+1)) (b : Blocks S univ m (l+1)) :
    Blocks T univ (n*m) (k+l+1) := by
  obtain ⟨c,w,x,_,p⟩ := a
  obtain ⟨d,v,y,_,q⟩ := b
  let row := fun i : Fin n × Fin m => f.row (w i.1) (v i.2)
  let col := fun i : Fin n × Fin m => f.col (x i.1) (y i.2)
  let cost := fun i : Fin n × Fin m =>
    (⟨(c i.1).val + (d i.2).val,by have := (c i.1).isLt; have := (d i.2).isLt; omega⟩ :
      Fin (k+l+1))
  have diag (i) : T (row i) (col i) :=
    (f.test _ _ _ _).mpr ⟨p.2.2.1 _,q.2.2.1 _⟩
  have cmp (i j) (e : cost i ≤ cost j) (h : T (row i) (col j)) : i = j := by
    obtain ⟨u,z⟩ := (f.test _ _ _ _).mp h
    have hu := rise p u
    have hz := rise q z
    change (c i.1).val + (d i.2).val ≤ (c j.1).val + (d j.2).val at e
    exact Prod.ext (p.2.2.2 _ _ (Fin.le_def.mpr (by omega)) u)
      (q.2.2.2 _ _ (Fin.le_def.mpr (by omega)) z)
  have pat : Pattern T univ row col (fun i j => cost i ≤ cost j) := by
    refine ⟨?_,fun _ => mem_univ _,diag,cmp⟩
    intro i j eq
    rcases le_total (cost i) (cost j) with le | le
    · exact cmp i j le (eq.symm ▸ diag j)
    · exact (cmp j i le (eq ▸ diag i)).symm
  apply blocks_iff.mpr
  simpa only [Fintype.card_prod,Fintype.card_fin] using pat.realize (c := cost)

theorem Product.free_mul (f : Product R S T) :
    freeWidth R univ * freeWidth S univ ≤ freeWidth T univ :=
  free_iff.mpr (one_block_iff.mp
    (f.blocks (k := 0) (l := 0) (one_block_iff.mpr (free_iff.mp le_rfl))
      (one_block_iff.mpr (free_iff.mp le_rfl))))

theorem Product.ordered_mul (f : Product R S T) : ordered R * ordered S ≤ ordered T := by
  by_cases a : ordered R = 0
  · simp [a]
  by_cases b : ordered S = 0
  · simp [b]
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero a
  obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero b
  have p := singleton_blocks_iff.mpr (ordered_pattern R)
  have q := singleton_blocks_iff.mpr (ordered_pattern S)
  rw [ek] at p ⊢
  rw [el] at q ⊢
  exact ordered_bound (f.blocks p q).triangular

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
