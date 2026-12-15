import Mettapedia.Analysis.SignedNetwork
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature

/-!
# Dispersion of the ordered paths

A weighted graph joins auxiliary lattice paths by elementary square
moves. The checker verifies the free reductions of the ordered words,
the quadratic comparison by integer elimination, and the total price
of each physical square under coarse translations.
-/

set_option autoImplicit false
open Finset
open scoped Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonPathDispersion

open Mettapedia.Analysis.SignedNetwork
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedPaths SU2WilsonAveragedBlock SU2WilsonAveragedClassical
open SU2WilsonBlockIntegration SU2WilsonAssembly.ScaleTwo
open MaxwellAveragedBlock (Cell cellPoint cellOffset)

abbrev Letter := Fin 4 × Bool
abbrev Word := List Letter

def back (a : Letter) : Letter := (a.1,!a.2)
def reverse (w : Word) : Word := w.reverse.map back

def cancel (a : Letter) : Word → Word
  | [] => [a]
  | b::w => if back a == b then w else a::b::w

def reduce : Word → Word
  | [] => []
  | a::w => cancel a (reduce w)

def boundary (p : Plane 4) : Word :=
  [(p.1.1,false),(p.1.2,false),(p.1.1,true),(p.1.2,true)]

def conjugate (t w : Word) := t ++ w ++ reverse t

def translated (μ : Fin 4) (ε : Cell 4) :=
  conjugate ((directions ε).map fun i => (i,false)) [(μ,false),(μ,false)]

section
variable {n : ℕ}

noncomputable def move (x : Site 4 n) (a : Letter) :=
  if a.2 then x - step a.1 else x + step a.1

noncomputable def finish (x : Site 4 n) : Word → Site 4 n
  | [] => x
  | a::w => finish (move x a) w

noncomputable def bond (U : Field n) (x : Site 4 n) (a : Letter) : SU2 :=
  if a.2 then (U (x - step a.1,a.1))⁻¹ else U (x,a.1)

noncomputable def eval (U : Field n) (x : Site 4 n) : Word → SU2
  | [] => 1
  | a::w => bond U x a * eval U (move x a) w

lemma undo (x : Site 4 n) (a : Letter) : move (move x a) (back a) = x := by
  rcases a with ⟨i,_|_⟩ <;> simp [move,back]

lemma back_bond (U : Field n) (x : Site 4 n) (a : Letter) :
    bond U (move x a) (back a) = (bond U x a)⁻¹ := by
  rcases a with ⟨i,_|_⟩ <;> simp [move,back,bond]

lemma finish_append (x : Site 4 n) (v w : Word) :
    finish x (v++w) = finish (finish x v) w := by
  induction v generalizing x <;> simp [finish, *]

lemma eval_append (U : Field n) (x : Site 4 n) (v w : Word) :
    eval U x (v++w) = eval U x v * eval U (finish x v) w := by
  induction v generalizing x <;> simp [finish,eval,mul_assoc, *]

lemma finish_reverse (x : Site 4 n) (w : Word) :
    finish (finish x w) (reverse w) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [finish, show reverse (a::w) = reverse w ++ [back a] by simp [reverse],
      finish_append,ih,finish,finish,undo]

lemma eval_reverse (U : Field n) (x : Site 4 n) (w : Word) :
    eval U (finish x w) (reverse w) = (eval U x w)⁻¹ := by
  induction w generalizing x with
  | nil => simp [eval,reverse]
  | cons a w ih =>
    rw [finish, show reverse (a::w) = reverse w ++ [back a] by simp [reverse],
      eval_append,ih,finish_reverse,eval,eval,back_bond,eval,mul_one,mul_inv_rev]

lemma finish_cancel (x : Site 4 n) (a : Letter) (w : Word) :
    finish x (cancel a w) = finish (move x a) w := by
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases h : back a = b
    · subst b
      simp [cancel,finish,undo]
    · simp [cancel,h,finish]

lemma eval_cancel (U : Field n) (x : Site 4 n) (a : Letter) (w : Word) :
    eval U x (cancel a w) = bond U x a * eval U (move x a) w := by
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases h : back a = b
    · subst b
      simp [cancel,eval,back_bond,undo]
    · simp [cancel,h,eval]

lemma finish_reduce (x : Site 4 n) (w : Word) : finish x (reduce w) = finish x w := by
  induction w generalizing x <;> simp [reduce,finish_cancel,finish, *]

lemma eval_reduce (U : Field n) (x : Site 4 n) (w : Word) : eval U x (reduce w) = eval U x w := by
  induction w generalizing x <;> simp [reduce,eval_cancel,eval, *]

lemma eval_translated (U : Field (doubleIndex n)) (x : Site 4 n) (μ : Fin 4) (ε : Cell 4) :
    eval U (doubleSite x) (translated μ ε) = path U (x,μ) ε := by
  have he (y : Site 4 (doubleIndex n)) (w : List (Fin 4)) :
      eval U y (w.map fun i => (i,false)) = walk U y w := by
    induction w generalizing y <;> simp [eval,bond,move,walk, *]
  have hf (y : Site 4 (doubleIndex n)) (w : List (Fin 4)) :
      finish y (w.map fun i => (i,false)) = endpoint y w := by
    induction w generalizing y <;> simp [finish,move,endpoint, *]
  unfold translated conjugate
  rw [eval_append,eval_append,finish_append,he,hf,endpoint_directions]
  simp only [finish,eval,bond,move,Bool.false_eq_true,ite_false,mul_one]
  rw [← MaxwellAveragedBlock.cellPoint_step, ← endpoint_directions (x+step μ) ε, ← hf (doubleSite (x+step μ)), eval_reverse, he]
  simp [path,connector,mul_assoc]

lemma finish_boundary (x : Site 4 n) (p : Plane 4) :
    finish x (boundary p) = x := by
  simp [boundary,finish,move]
  abel

lemma eval_boundary (U : Field n) (x : Site 4 n) (p : Plane 4) :
    eval U x (boundary p) = holonomy (fun j => U (linkAt (x,p) j)) := by
  have h : x + step p.1.1 + step p.1.2 - step p.1.1 = x + step p.1.2 := by abel
  simp [boundary,eval,bond,move,h,holonomy,linkAt,mul_assoc]

lemma reverse_reverse (w : Word) : reverse (reverse w) = w := by
  simp only [reverse, ← List.map_reverse, List.reverse_reverse,List.map_map]
  have hb : back ∘ back = id := by funext a; simp [back]
  rw [hb,List.map_id]

lemma finish_eq {v w : Word} (x : Site 4 n) (h : finish x (v ++ reverse w) = x) :
    finish x v = finish x w := by
  rw [finish_append] at h
  have he := finish_reverse (finish x v) (reverse w)
  rwa [reverse_reverse,h,eq_comm] at he

theorem square_edge (U : Field n) (x : Site 4 n) (v w t : Word) (p : Plane 4)
    (h : reduce (v ++ reverse w) = reduce (conjugate t (boundary p))) :
    ‖quaternion (eval U x v) - quaternion (eval U x w)‖^2 =
      2 * plaquetteAction (finish x t,p) U := by
  have hf := congrArg (finish x) h
  rw [finish_reduce,finish_reduce,conjugate,finish_append x (t ++ boundary p),finish_append x t,
    finish_boundary,finish_reverse] at hf
  have hg := congrArg (eval U x) h
  rw [eval_reduce,eval_reduce,eval_append,finish_eq x hf,eval_reverse,
    conjugate,eval_append,eval_append,finish_append,finish_boundary,eval_reverse,eval_boundary] at hg
  have hu := congrArg (fun q : ℍ => ‖q‖^2)
    (show (quaternion (eval U x v) - quaternion (eval U x w)) * quaternion (eval U x w)⁻¹ =
      quaternion (eval U x v * (eval U x w)⁻¹) - 1 by
      rw [sub_mul,← quaternion_mul,← quaternion_mul,mul_inv_cancel,quaternion_one])
  rw [norm_mul,norm_quaternion,mul_one,norm_quaternion_sub_one_sq,hg,
    WilsonBianchi.potential_conjugate] at hu
  rw [plaquetteAction_apply]
  exact hu

end

/-- A witness supplies a starting path to a positively oriented square.
The two vertices can be presented in either order. -/
structure Tile where
  stem : Word
  plane : Plane 4

def peel : ℕ → Word → Word × Word
  | 0, w => ([],w)
  | _+1, [] => ([],[])
  | k+1, a::w =>
    if w.getLast? == some (back a) then
      let (v,r) := peel k w.dropLast
      (a::v,r)
    else ([],a::w)

def origin (a : Letter) := if a.2 then [a] else []

def candidate (v w : Word) : Tile :=
  let (t,r) := peel 12 (reduce (v ++ reverse w))
  let a := r[0]?.getD (0,false)
  let b := r[1]?.getD (1,false)
  let p : Plane 4 := if h : a.1 < b.1 then ⟨(a.1,b.1),h⟩
    else if h : b.1 < a.1 then ⟨(b.1,a.1),h⟩ else ⟨(0,1), by decide⟩
  ⟨t ++ origin a ++ origin b,p⟩

def Tile.valid (s : Tile) (v w : Word) : Bool :=
  let target := reduce (conjugate s.stem (boundary s.plane))
  reduce (v ++ reverse w) == target || reduce (w ++ reverse v) == target

theorem Tile.cost {s : Tile} {v w : Word} (hs : s.valid v w = true)
    {n : ℕ} (U : Field n) (x : Site 4 n) :
    ‖quaternion (eval U x v) - quaternion (eval U x w)‖^2 =
      2 * plaquetteAction (finish x s.stem,s.plane) U := by
  simp only [valid,Bool.or_eq_true,beq_iff_eq] at hs
  rcases hs with h|h
  · exact square_edge U x _ _ _ _ h
  · rw [norm_sub_rev]
    exact square_edge U x _ _ _ _ h

/-- The arithmetic checker uses fixed-width natural-number fields.
Word letters have four bits, edge records ten decimal digits. -/
structure Network where
  words : ℕ
  size : ℕ
  edges : ℕ
  labels : ℕ
  steps : ℕ

namespace Network

def chunks (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x%base :: chunks base n (x/base)

def letter (n : ℕ) : Letter := (⟨(n-1)%4, Nat.mod_lt _ (by decide)⟩,decide (5 ≤ n))

def word (g : Network) (i : ℕ) : Word :=
  ((chunks 16 16 (g.words / 16^(16*i))).filter (· != 0)).map letter

def edgesOf (g : Network) : List Edge :=
  (chunks 10000000000 g.size g.edges).map fun n =>
    Edge.mk (n/100%100) (n%100) (Int.ofNat (n/10000))

def labelsOf (g : Network) := chunks 100 16 g.labels

def tile (g : Network) (e : Edge) : Tile := candidate (g.word e.a) (g.word e.b)

def geometry (g : Network) :=
  g.edgesOf.all fun e => (g.tile e).valid (g.word e.a) (g.word e.b)

def positive (g : Network) (k : ℕ) :=
  compareVariance g.edgesOf g.labelsOf g.steps (k*512) 20000000

end Network

/- The notation expands a flat table to a single integer. The kernel
checks every geometric and arithmetic condition on its decoded value. -/
local macro "pathNumbers% " bytes:str : term => do
  let mut acc := 0
  for s in ((bytes.getString.splitToList fun c => c.isWhitespace).filter (· != "")).reverse do
    let mut w := 0
    if s.length > 16 then Lean.Macro.throwError "path too long"
    for a in s.toList.reverse do
      let i := "abcdABCD".toList.idxOf a
      if i ≥ 8 then Lean.Macro.throwError "invalid direction"
      w := w * 16 + i + 1
    acc := acc * (16^16) + w
  return Lean.Syntax.mkNumLit (toString acc)

local macro "pathWeights% " bytes:str : term => do
  let mut acc := 0
  for s in ((bytes.getString.splitToList fun c => c.isWhitespace).filter (· != "")).reverse do
    let [a,b,w] := (s.splitOn ",").filterMap String.toNat?
      | Lean.Macro.throwError "expected two indices and a weight"
    if a ≥ 100 || b ≥ 100 || w ≥ 1000000 then Lean.Macro.throwError "entry too large"
    acc := acc * 10000000000 + w*10000 + a*100 + b
  return Lean.Syntax.mkNumLit (toString acc)


def bits : List (Cell 4) :=
  [![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,0,1,1],
   ![0,1,0,0], ![0,1,0,1], ![0,1,1,0], ![0,1,1,1],
   ![1,0,0,0], ![1,0,0,1], ![1,0,1,0], ![1,0,1,1],
   ![1,1,0,0], ![1,1,0,1], ![1,1,1,0], ![1,1,1,1]]

lemma sum_bits {E : Type*} [AddCommMonoid E] (f : Cell 4 → E) :
    (bits.map f).sum = ∑ b, f b := by
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ Cell 4 :=
    ⟨fun b => ![b.1,b.2.1,b.2.2.1,b.2.2.2],
     fun b => (b 0,b 1,b 2,b 3),fun _ => rfl,fun _ => by funext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e f]
  simp only [bits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Fintype.sum_prod_type,Fin.sum_univ_two,add_assoc]
  rfl

namespace Network

def identifies (g : Network) (μ : Fin 4) : List ℕ → List (Cell 4) → Bool
  | [], [] => true
  | i::is, b::bs =>
    (g.word i == reduce (translated μ b)) && g.identifies μ is bs
  | _, _ => false

def valid (g : Network) (μ : Fin 4) (k : ℕ) :=
  g.positive k && g.geometry && g.identifies μ g.labelsOf bits &&
    g.edgesOf.all (fun e => decide (0 ≤ e.w))

variable {n : ℕ}

noncomputable def vectors (g : Network) (U : Field (doubleIndex n)) (x : Site 4 n) (i : ℕ) :=
  quaternion (eval U (doubleSite x) (g.word i))

theorem terminal_values {g : Network} {μ : Fin 4} (U : Field (doubleIndex n)) (x : Site 4 n)
    (ids : List ℕ) (bs : List (Cell 4)) (h : g.identifies μ ids bs = true) :
    ids.map (g.vectors U x) = bs.map (fun b => quaternion (path U (x,μ) b)) := by
  induction ids generalizing bs with
  | nil => cases bs <;> simp_all [identifies]
  | cons i l ih =>
    cases bs with
    | nil => simp [identifies] at h
    | cons b bs =>
      simp only [identifies,Bool.and_eq_true,beq_iff_eq] at h
      rw [List.map_cons,List.map_cons,ih bs h.2]
      simp only [vectors,h.1,eval_reduce,eval_translated]

theorem variance {g : Network} {μ : Fin 4} {k : ℕ} (h : g.valid μ k = true)
    (U : Field (doubleIndex n)) (x : Site 4 n) :
    1 - ‖mean U (x,μ)‖^2 ≤
      k / 10000000 * energy (g.vectors U x) g.edgesOf := by
  simp only [valid,Bool.and_eq_true] at h
  have he := g.terminal_values U x _ _ h.1.2
  have hx : (g.labelsOf.map (g.vectors U x)).sum = (16:ℝ) • mean U (x,μ) := by
    rw [he,sum_bits]
    exact SU2WilsonAveragedCurvature.sum_eq_smul_average _
  have hn : (g.labelsOf.map (fun i => ‖g.vectors U x i‖^2)).sum = 16 := by
    change (g.labelsOf.map ((fun a => ‖a‖^2) ∘ g.vectors U x)).sum = 16
    rw [← List.map_map,he]
    norm_num [bits]
  have hl : g.labelsOf.length = 16 := by
    have hu := congrArg List.length he
    simpa [bits] using hu
  have hr := compareVariance_sound (g.vectors U x) _ _ _ _ _ h.1.1.1
  rw [hn,hx,hl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<16)] at hr
  push_cast at hr
  linarith only [hr]

end Network

def delta : Word → Fin 4 → ℤ
  | [], _ => 0
  | a::w, i => (if i = a.1 then (if a.2 then -1 else 1) else 0) + delta w i

def residue (t : Tile) : Cell 4 :=
  fun i => ⟨(delta t.stem i % 2).toNat,by omega⟩

abbrev Bill := List (Tile × ℕ)

def Network.bill (g : Network) : Bill := g.edgesOf.map fun e => (g.tile e,e.w.toNat)

def siteCode (p : Plane 4) (x : Fin 4 → ℕ) :=
  (((4*p.1.1.val+p.1.2.val)*4+x 0)*4+x 1)*16 + 4*x 2 + x 3

def parity (t : Tile) : ℕ := siteCode t.plane (fun i => (residue t i).val)

def position (t : Tile) : ℕ := siteCode t.plane (fun i => (delta t.stem i).toNat)

def withinCells (μ : Fin 4) (t : Tile) : Bool :=
  [0,1,2,3].all fun i : Fin 4 =>
    decide (0 ≤ delta t.stem i ∧ delta t.stem i +
      (if i = t.plane.1.1 ∨ i = t.plane.1.2 then 1 else 0) ≤ if i = μ then 3 else 1)

/- The labels are only used for an upper bound. Even a collision
between two different tiles would charge them against a common budget. -/
namespace Billing

abbrev Ledger := List (ℕ × ℕ)

def put (i c : ℕ) : Ledger → Ledger
  | [] => [(i,c)]
  | (j,w)::xs => if i == j then (j,c+w)::xs else (j,w)::put i c xs

def tally (code : Tile → ℕ) : Bill → Ledger
  | [] => []
  | (t,c)::l => put (code t) c (tally code l)

def fits (code : Tile → ℕ) (l : Bill) :=
  (tally code l).all (fun a => decide (a.2 ≤ 100000))

def lookup (i : ℕ) : Ledger → ℕ
  | [] => 0
  | (j,w)::xs => if i == j then w else lookup i xs

lemma lookup_put (i j c : ℕ) (l : Ledger) :
    lookup i (put j c l) = (if i = j then c else 0) + lookup i l := by
  induction l with
  | nil => simp [put,lookup]
  | cons a l ih =>
    obtain ⟨k,w⟩ := a
    by_cases hj : j = k
    · subst k
      simp only [put,beq_self_eq_true,ite_true,lookup,beq_iff_eq]
      split <;> simp
    · simp only [put,beq_iff_eq,hj,ite_false,lookup,ih]
      split_ifs <;> simp_all

lemma lookup_tally (code : Tile → ℕ) (i : ℕ) (l : Bill) :
    lookup i (tally code l) =
      (l.map fun a => if i = code a.1 then a.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,c⟩ := a
    simp [tally,lookup_put,ih]

lemma lookup_le (i : ℕ) (l : Ledger) (h : l.all (fun a => decide (a.2 ≤ 100000)) = true) :
    lookup i l ≤ 100000 := by
  induction l with
  | nil => simp [lookup]
  | cons a l ih =>
    obtain ⟨j,w⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [lookup]
    split
    · exact h.1
    · exact ih h.2

noncomputable def cost (l : Bill) (f : Tile → ℝ) :=
  (l.map fun a => (a.2:ℝ) * f a.1).sum

lemma cost_append (l r : Bill) (f : Tile → ℝ) :
    cost (l++r) f = cost l f + cost r f := by simp [cost]

lemma sum_cost {ι : Type*} [Fintype ι] (l : Bill) (f : ι → Tile → ℝ) :
    ∑ i, cost l (f i) = cost l (fun t => ∑ i, f i t) := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    simp only [cost,List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum] at ih ⊢
    rw [ih]

theorem cost_le {ι : Type*} (l : Bill) (code : Tile → ℕ) (tag : Tile → ι)
    (key : ι → ℕ) (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ a ∈ l, tag a.1 ∈ s ∧ code a.1 = key (tag a.1))
    (h : fits code l = true) :
    cost l (fun t => f (tag t)) ≤ 100000 * ∑ i ∈ s, f i := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (lookup (key i) (tally code l):ℝ) * f i := by
      clear h
      induction l with
      | nil => simp [cost,tally,lookup]
      | cons a l ih =>
        obtain ⟨t,c⟩ := a
        obtain ⟨ht,he⟩ := hs (t,c) (List.mem_cons_self ..)
        have hi := ih fun a ha => hs a (List.mem_cons_of_mem _ ha)
        simp only [cost,List.map_cons,List.sum_cons,tally,lookup_put,Nat.cast_add,
          add_mul,sum_add_distrib] at hi ⊢
        refine add_le_add ?_ hi
        have hle := single_le_sum (f := fun i =>
          ((if key i = code t then c else 0 : ℕ):ℝ) * f i)
          (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf i)) ht
        rw [ite_eq_left he.symm] at hle
        exact hle
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast lookup_le (key i) _ h) (hf i)

end Billing

open Billing
variable {n : ℕ}

noncomputable def tileAction (U : Field (doubleIndex n)) (x : Site 4 n) (t : Tile) :=
  plaquetteAction (finish (doubleSite x) t.stem,t.plane) U

lemma Network.charge {g : Network} {μ : Fin 4} {k : ℕ} (h : g.valid μ k = true)
    (U : Field (doubleIndex n)) (x : Site 4 n) :
    1 - ‖mean U (x,μ)‖^2 ≤
      k / 5000000 * cost g.bill (tileAction U x) := by
  refine (Network.variance h U x).trans ?_
  have he : energy (g.vectors U x) g.edgesOf = 2 * cost g.bill (tileAction U x) := by
    simp only [valid,Bool.and_eq_true,geometry,List.all_eq_true,decide_eq_true_eq] at h
    rw [energy,cost,bill,← List.sum_map_mul_left,List.map_map]
    congr 1
    refine List.map_congr_left fun e hm => ?_
    have ht := Tile.cost (h.1.1.2 e hm) U (doubleSite x)
    simp only [vectors,ht,Function.comp_apply,tileAction]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (h.2 e hm)]
    ring
  rw [he]
  exact le_of_eq (by ring)

lemma finish_offset (x : Site 4 n) (w : Word) (i : Fin 4) :
    finish x w i = x i + (delta w i : ZMod (n+3)) := by
  induction w generalizing x with
  | nil => simp [finish,delta]
  | cons a w ih =>
    rw [finish, ih, delta]
    rcases a with ⟨j,_|_⟩ <;> by_cases hi : i = j <;>
      simp [move,step,hi,sub_eq_add_neg,add_assoc]

noncomputable def shift (n : ℕ) (t : Tile) : Site 4 n :=
  fun i => ((delta t.stem i / 2 : ℤ) : ZMod (n+3))

lemma finish_cell (x : Site 4 n) (t : Tile) :
    finish (doubleSite x) t.stem = cellPoint (x + shift n t) (residue t) := by
  rw [cellPoint,doubleSite_add]
  funext i
  rw [finish_offset,Pi.add_apply,Pi.add_apply,add_assoc (doubleSite x i)]
  congr 1
  change _ = doubleCoordinate n ((delta t.stem i / 2 : ℤ) : ZMod (n+3)) +
    (((delta t.stem i % 2).toNat : ℕ) : ZMod (doubleIndex n + 3))
  rw [doubleCoordinate_intCast, ← Int.cast_natCast, ← Int.cast_add]
  congr 1
  omega

noncomputable def labelCost (U : Field (doubleIndex n)) (a : Plane 4 × Cell 4) :=
  ∑ x : Site 4 n, plaquetteAction (cellPoint x a.2, a.1) U

lemma label_cost_eq (U : Field (doubleIndex n)) (t : Tile) :
    (∑ x : Site 4 n, tileAction U x t) = labelCost U (t.plane,residue t) := by
  simp only [tileAction,finish_cell,labelCost]
  exact Equiv.sum_comp (Equiv.addRight (shift n t))
    (fun x => plaquetteAction (cellPoint x (residue t),t.plane) U)

lemma label_cost_total (U : Field (doubleIndex n)) :
    ∑ a, labelCost U a = totalAction (doubleIndex n) U := by
  simp only [labelCost, Fintype.sum_prod_type, totalAction, ContinuousMap.sum_apply]
  rw [sum_comm (s := (univ : Finset (Site 4 (doubleIndex n))))]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact MaxwellAveragedBlock.sum_cells (fun x => plaquetteAction (x,p) U)

lemma cost_total (U : Field (doubleIndex n)) (l : Bill) (h : fits parity l = true) :
    ∑ x, cost l (tileAction U x) ≤ 100000 * totalAction (doubleIndex n) U := by
  rw [sum_cost,← label_cost_total]
  simp_rw [label_cost_eq]
  refine cost_le l parity (fun t => (t.plane,residue t))
    (fun a => siteCode a.1 (fun i => (a.2 i).val)) univ (labelCost U)
    (fun i => ?_) (fun a _ => ⟨mem_univ _,rfl⟩) h
  exact sum_nonneg fun x _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1

/-- The positive squares contained in the union of two adjacent two-cells,
including the squares that cross the interface. -/
noncomputable def near (l : Link 4 n) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.filter fun p => ∀ i, (p.1 i - doubleSite l.1 i).val +
    (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 else 0) ≤ if i = l.2 then 3 else 1

lemma local_cost (U : Field (doubleIndex n)) (x : Site 4 n) (μ : Fin 4) (l : Bill)
    (h : fits position l = true)
    (hc : l.all (fun a => withinCells μ a.1) = true) :
    cost l (tileAction U x) ≤ 100000 * ∑ p ∈ near (x,μ), plaquetteAction p U := by
  let tag (t : Tile) : Plaquette 4 (doubleIndex n) := (finish (doubleSite x) t.stem,t.plane)
  let coord (p : Plaquette 4 (doubleIndex n)) (i : Fin 4) := (p.1 i - doubleSite x i).val
  refine cost_le l position tag (fun p => siteCode p.2 (coord p)) (near (x,μ))
    (fun p => plaquetteAction p U) (fun p => ?_) ?_ h
  · rw [plaquetteAction_apply]
    exact (potential_bounds _).1
  intro a ha
  have he := List.all_eq_true.mp hc a ha
  simp only [withinCells,List.all_eq_true,decide_eq_true_eq] at he
  have hm (i : Fin 4) : i ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases i <;> decide
  have hv (i : Fin 4) : coord (tag a.1) i = (delta a.1.stem i).toNat := by
    obtain ⟨hl,hu⟩ := he i (hm i)
    simp only [coord,tag,finish_offset,add_sub_cancel_left]
    rw [← Int.toNat_of_nonneg hl,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt]
    · omega
    · simp only [doubleIndex]
      omega
  constructor
  · refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    change coord (tag a.1) i +
      (if i = a.1.plane.1.1 ∨ i = a.1.plane.1.2 then 1 else 0) ≤ if i = μ then 3 else 1
    rw [hv]
    obtain ⟨hl,hu⟩ := he i (hm i)
    split_ifs at * <;> omega
  · rw [show coord (tag a.1) = _ from funext hv]
    rfl

lemma local_bound (U : Field (doubleIndex n)) (x : Site 4 n) {μ : Fin 4}
    {g : Network} (h : g.valid μ 29 = true)
    (hf : fits position g.bill = true ∧ g.bill.all (fun a => withinCells μ a.1) = true) :
    1-‖mean U (x,μ)‖^2 ≤ 29/50 * ∑ p ∈ near (x,μ), plaquetteAction p U := by
  have h₁ := Network.charge h U x
  have h₂ := local_cost U x μ g.bill hf.1 hf.2
  push_cast at h₁
  linarith only [h₁,h₂]
section Certificates

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def totalA : Network where
  words := pathNumbers% "
    cadaDC badaDB abdBaaDA acdCaaDA adbaBaDA adcaCaDA abcBaaCA acbaBaCA acdaDaCA acabaBCA
    acadaDCA acdaaCDA abdaDaBA abdaaBDA dbaBabDB dabaDB daabDB dbaaDB cbaBabCB cabaCB
    caabCB cbaaCB abdaBaDA acdaCaDA abcaBaCA acbaaBCA abcaaBCA acaC adaD bcadaDCB
    abcdaDaCBA abcdaDCB abaB bacaCB abcaCaBA bacdaDCB abcaCB abcdaDCaBA aa daaD caaC
    cdaaDC baaB bdaaDB bcaaCB bcdaaDCB adaaDA acaaCA acdaaDCA abaaBA abdaaDBA abcaaCBA
    abcdaaDCBA"
  size := 70
  edges := pathWeights% "
    0,40,54271 0,41,31837 1,42,51385 1,43,25845 2,22,28826 2,46,2063 3,23,50000 3,46,2239
    4,22,2063 4,46,28826 5,23,2239 5,46,49999 6,24,17375 6,47,1369 7,25,4059 7,47,14232
    8,47,22864 8,48,13419 9,25,14232 9,47,4059 10,47,13419 10,48,22864 11,23,24160
    11,48,4480 12,49,48614 12,50,24490 13,22,24443 13,50,4119 14,16,9250 14,17,21173
    15,16,21173 15,17,9250 16,39,3225 17,43,3225 18,20,7650 18,21,27079 19,20,27079
    19,21,7650 20,40,4082 21,44,4082 24,26,4948 25,26,2224 26,51,3606 27,38,100000
    27,40,15233 27,47,13812 28,38,100000 28,39,7184 28,46,8763 29,35,23002 29,44,14368
    29,45,43228 30,37,23035 30,51,12882 30,52,43083 31,35,8637 31,36,60763 31,37,8609
    32,36,87303 32,38,100000 32,42,12038 32,49,11619 33,35,5116 33,36,6314 33,42,5031
    33,44,16794 34,36,6418 34,37,6869 34,49,7665 34,51,17166"
  labels := 52515049484746384544434241403938
  steps := 52

private theorem totalA_valid : totalA.valid 0 114 = true := by decide +kernel

private def totalB : Network where
  words := pathNumbers% "
    abAb babA dcbCbD dbcbCD dcbbCD cbdbDC acAdbbDC cadAbbDC cdCbcbDC cdabAbDC cdbCbcDC
    cdCbbcDC cdbabADC cdbbaDAC cdbbDaCA bcdbDbCB adbDbA abdbDA adcbCbDA adbcbCDA acbdbDCA
    adcbbDCA acdbbCDA abbdbDBA abcbdbDCBA abcdbDbCBA bcdbDC bdcbCD adbAbD adAbabAD adAbbD
    adbbAD dabAbaDA dbabDA dbbaDA dabbDA acbAbC acAbabAC acAbbC acbbAC cabAbaCA cbabCA
    cbbaCA cabbCA acdAbbDC cadbAbDC cdbabDAC cdbbaDCA bdbcbCBD bdcbbCBD bcbdbDBC adcbbCDA
    cdabbDCA acdbbADC acdbAbDC cdbabDCA bdbD bcbdbDCB abcbCA cadbbDCA acdbbDAC cdabbADC
    cadbbADC cdabbDAC cadbbDAC bcbC bb dbbD cbbC cdbbDC bdbbDB bcbbCB bcdbbDCB abbA adbbDA
    acbbCA acdbbDCA abdbbDBA abcbbCBA abcdbbDCBA"
  size := 106
  edges := pathWeights% "
    0,66,13189 0,73,50000 1,66,49999 1,73,13189 2,4,16666 2,67,10000 3,4,10000 3,67,16666
    5,68,29915 5,69,29935 6,44,3963 6,69,1028 7,45,15408 7,69,3183 8,11,16666 8,69,10000
    9,61,15408 9,69,15408 10,11,10000 10,69,16666 12,61,15408 12,69,15408 13,46,15408
    13,69,3183 14,47,3963 14,69,1028 15,26,4909 15,72,17935 16,73,4267 16,74,20300
    17,73,39849 17,77,8245 18,51,50000 18,74,49999 19,51,50000 19,74,49999 20,75,20591
    20,76,20591 21,51,3166 21,76,3166 22,51,3166 22,76,3166 23,73,8245 23,77,39849
    24,78,39704 24,79,39704 25,78,39704 25,79,39704 26,65,17935 27,49,10000 27,56,16666
    28,30,14264 28,31,25000 29,30,25000 29,31,14264 30,67,2778 31,74,2778 32,34,14264
    32,35,24999 33,34,24999 33,35,14264 34,67,2778 35,74,2778 36,38,13282 36,39,25000
    37,38,25000 37,39,13282 38,68,4315 39,75,4315 40,42,13282 40,43,25000 41,42,24999
    41,43,13282 42,68,4315 43,75,4315 44,54,19182 45,62,15408 46,63,15408 47,55,19182
    48,49,16666 48,56,10000 50,57,3942 50,65,14425 52,55,19182 52,59,3963 53,54,19182
    53,60,3963 56,66,100000 56,67,4773 56,70,15758 57,71,37704 57,72,52149 58,73,100000
    58,75,8873 58,78,35577 59,64,1658 59,76,2687 60,64,1658 60,76,2687 61,62,3183
    61,63,3183 62,64,6369 63,64,6369 65,66,100000 65,68,10035 65,71,26069"
  labels := 79787773767574737271706669686766
  steps := 79

private theorem totalB_valid : totalB.valid 1 114 = true := by decide +kernel

private def totalC : Network where
  words := pathNumbers% "
    acAc dcDc cacA dbcBcD dcbcBD dbccBD bdcDcB badAccDB bdBcbcDB bdcBcbDB bdBccbDB
    bdcacADB bdccaDAB bccdcDCB adcDcA acbcBA accdcDCA abccBCAc badccDBA abdccDAB adcAcD
    adAcacAD adAccD adccAD dacAcaDA bdcacDAB abAcaBcA dacbcBDA abAcaBAc abAcBacA dcabcBDA
    dcacDA dccaDA daccDA bcBc cdcD bdacAcDB abcBcA abcBAc abcdcDBA abAcBc badcAcDB
    bdaccADB badccDAB badccADB bdaccDAB cc dccD cdccDC bccB bdccDB bcdccDCB accA adccDA
    acdccDCA abccBA abdccDBA abcdccDCBA"
  size := 76
  edges := pathWeights% "
    0,46,21471 0,52,46793 1,46,1714 1,47,4751 2,46,46793 2,52,21471 3,5,25000 3,47,10000
    4,5,10000 4,47,25000 6,49,7290 6,50,17588 7,41,19670 7,50,4883 8,10,25000 8,50,10000
    9,10,10000 9,50,25000 11,42,23836 11,50,23836 12,25,23194 12,50,5758 13,49,34038
    13,51,82411 14,52,8155 14,53,26373 15,52,90401 15,55,48349 16,52,22738 16,54,73626
    17,38,3345 17,55,2227 18,43,3105 18,56,3105 19,43,3105 19,56,3105 20,22,18523
    20,23,24413 21,22,24413 21,23,18523 22,47,2071 23,53,2071 24,32,18236 24,33,23996
    25,45,23194 26,29,7565 26,37,2157 27,30,5170 27,33,49999 28,38,3132 28,40,10934
    29,40,2601 30,31,50000 31,32,27176 31,33,15385 32,47,2147 33,53,2147 34,40,1987
    34,46,46878 34,49,100000 35,46,95248 35,47,8046 35,48,28765 36,41,3562 36,42,18945
    36,50,33298 37,38,1584 37,55,6253 39,55,100000 39,56,7402 39,57,33646 41,44,34022
    42,44,5143 42,45,5477 43,44,13598 43,45,11240"
  labels := 57555655545253525149504948464746
  steps := 57

private theorem totalC_valid : totalC.valid 2 114 = true := by decide +kernel

private def totalD : Network where
  words := pathNumbers% "
    adAd bdBd cdCd dadA dbdB dcdC bdcdCB bcadAdCB bcddaCAB adbdBA adcdCA abcdCdBA bacddCBA
    abcddCAB bacddACB bcdadACB bcdadCAB bcaddACB bcaddCAB bacddCAB dd cddC bddB bcddCB
    addA acddCA abddBA abcddCBA"
  size := 36
  edges := pathWeights% "
    0,20,32249 0,24,49999 1,20,36507 1,22,50000 2,20,30736 2,21,49999 3,20,50000
    3,24,32249 4,20,49999 4,22,36507 5,20,50000 5,21,30736 6,22,100000 6,23,58671
    7,17,31872 7,23,4364 8,16,24200 8,23,1784 9,24,100000 9,26,70995 10,24,100000
    10,25,47480 11,26,58951 11,27,100000 12,19,1393 12,27,1393 13,19,1393 13,27,1393
    14,17,2541 14,19,2541 15,16,1293 15,17,3601 15,23,43926 16,18,5721 17,18,1733
    18,19,4817"
  labels := 27272626252524242323222221212020
  steps := 27

private theorem totalD_valid : totalD.valid 3 114 = true := by decide +kernel

private def localA : Network where
  words := pathNumbers% "
    cdaDaC cadaDC cbdBaaDC cdbaBaDC cdabaBDC cdaabDBC bacaCB dbaaDB bdBabaDB bdaaBD
    bdaacDCB cbaaCB bcadaDCB bcaaBC cbdaaDCB bdcaaDCB bcdaaDBC adcaCaDA adacaCDA adaacDCA
    acdaDaCA abdaDaBA abadaDBA adbaaDBA acbaaCBA abcdaDaCBA abcdaaCDBA adbaBD bdBabaBD
    dabaDB bcBabaBC cabaCB cabaBC cbdaBaDC cdabaDBC abdaBaDA adcaaCDA adacaDCA adcaaDCA
    abcaBaCA abcdaCaDBA badcaDCB abcdaCDaBA acaC adaD dabaBD acbaBaCA abcaCaBA abdaaBDA
    adbaaBDA abcaaBCA acbaaBCA abcaCB cdbaaBDC bacdaDCB bdacaDCB cbdaaDBC cbdaaBDC
    cdbaaDBC adbaBaDA abcdaDCaBA abaB abcdaDCB aa daaD caaC cdaaDC baaB bdaaDB bcaaCB
    bcdaaDCB adaaDA acaaCA acdaaDCA abaaBA abdaaDBA abcaaCBA abcdaaDCBA"
  size := 103
  edges := pathWeights% "
    0,65,49999 0,66,35128 1,65,35128 1,66,50000 2,33,24999 2,66,26255 3,53,25000
    3,66,25000 4,53,25000 4,66,25000 5,34,25000 5,66,26255 6,52,25896 6,69,51769
    7,29,31307 7,68,31307 8,29,31307 8,68,31307 9,28,37384 9,68,37431 10,55,100000
    10,68,56636 11,31,49999 11,69,26917 12,54,48230 12,70,100000 13,30,50000 13,69,26917
    14,56,23082 14,70,23082 15,55,100000 15,70,100000 16,56,23082 16,70,23082 17,36,37316
    17,71,37935 18,37,31341 18,71,31341 19,37,31341 19,71,31341 20,72,29743 20,73,100000
    21,74,49999 21,75,31100 22,74,31100 22,75,50000 23,49,37120 23,75,36719 24,51,35484
    24,76,37154 25,60,65220 25,77,100000 26,40,100000 26,77,100000 27,45,64231 27,59,58220
    28,45,37384 29,45,62568 30,32,26917 31,32,26917 32,65,42529 33,57,24999 34,58,25000
    35,48,37120 35,59,36719 36,38,37316 37,38,62064 38,73,100000 39,46,37154 39,50,35484
    40,42,37799 41,54,100000 41,55,100000 42,60,43363 43,63,100000 43,65,100000
    43,72,100000 44,63,100000 44,64,35768 44,71,41779 45,64,57505 46,51,64515 46,72,57470
    47,60,50416 47,74,23947 47,76,34779 48,49,26560 48,75,62879 49,59,62879 50,51,25691
    50,76,64515 52,61,76052 52,62,49583 53,57,26255 53,58,26255 54,62,39101 56,57,47488
    56,58,47488 59,71,42494 60,62,54578 61,63,100000 61,67,35002 61,74,45421"
  labels := 77767574737271637069686766656463
  steps := 77

private theorem localA_valid : localA.valid 0 29 = true := by decide +kernel

private def localB : Network where
  words := pathNumbers% "
    abAb dbabAD cbabAC cbdbDC cbbaCA cadAbbDC cdabAbDC cdbabADC bcdCbbDB bdbbcDCB bcdbDbCB
    bcbabACB bcbbaCAB bcdbbCDB bcdbbDBC dabbDA adbbbDBA cabbCA acAbabCA acdbbDAC bacbbCBA
    abcbdbDCBA abcdbDbCBA adbAbD adAbbaDA adAbbD adbAbaDA dbabDA dbbbDaBA cbabCA cadbAbDC
    cdabbADC bcdbCbDB bdcbbCDB bdbbaDBA bcbabCAB abcdCbDA abdcbCDA dabbbDBA acbdbCDA
    acdbbCAD bacbbCAB abcdbCbDBA abcdbbCBDA abcdbbCDBA bdbabDBA dbabbDBA dbbbaDBA bdbbDaBA
    dbbabDBA cadbbADC bcabbCAB acdbbACD bdbD bdbcbCDB bdbcbDCB bdcbbDCB abcbCA acdbbCDA
    bcdbDC acdbbADC abdbDA bcbC abcdbCDA bb dbbD cbbC cdbbDC bdbbDB bcbbCB bcdbbDCB abbA
    adbbDA acbbCA acdbbDCA abdbbDBA abcbbCBA abcdbbDCBA"
  size := 100
  edges := pathWeights% "
    0,64,75364 0,71,100000 1,27,27624 1,65,23535 2,29,29666 2,66,26523 3,59,51036
    3,67,100000 4,29,26523 4,66,29666 5,30,31218 5,67,31218 6,30,31218 6,67,31218
    7,31,37563 7,67,37540 8,32,33247 8,68,33285 9,55,24609 9,68,24470 10,59,41669
    10,70,49999 11,35,50000 11,69,50000 12,35,50000 12,69,49999 13,32,33247 13,70,33329
    14,59,50000 14,70,41669 15,27,23529 15,72,23535 16,38,41312 16,75,63659 17,29,50000
    17,73,23829 18,29,23829 18,73,49999 19,60,100000 19,74,40667 20,41,57930 20,76,24635
    21,76,50000 21,77,49999 22,76,50000 22,77,49999 23,25,17580 23,26,20632 24,25,20632
    24,26,17580 25,65,35152 26,72,35152 28,47,49999 28,48,35673 30,50,62459 31,50,37563
    33,54,24609 33,56,24470 34,45,50000 34,48,50000 35,51,46952 36,61,50000 36,63,50000
    37,61,50000 37,63,50000 38,46,41309 39,58,100000 39,63,49379 40,52,100000 40,58,31110
    41,51,100000 42,44,49999 42,63,31385 43,44,31385 43,63,50000 44,77,100000 45,49,35673
    46,49,41312 47,49,49999 48,68,42069 50,60,52340 52,60,100000 53,64,100000 53,65,28652
    53,68,100000 54,55,17730 54,68,42143 55,56,42143 56,70,66714 57,71,100000 57,73,50620
    57,76,100000 58,74,100000 59,62,100000 61,71,100000 61,72,36340 61,75,37228
    62,64,100000 62,66,48963 62,69,16660"
  labels := 77767571747372717069686467666564
  steps := 77

private theorem localB_valid : localB.valid 1 29 = true := by decide +kernel

private def localC : Network where
  words := pathNumbers% "
    acAc bcBc cbcB adAccD ccdcDC cdcacADC abAccB badAccDB bdacAcDB bcdccDBC abcBcA acbcBA
    acdcDA adbcBcDA adcbcBDA adccAD adcccDCA cadccDCA abAcacBA abcAcaBA adbccDBA
    abccdcDCBA adcAcD bdcBcD bdBcbcBD bdBccD bdccBD cdaccADC abAccaBA bacAcaBA bcacBA
    bccaBA baccBA badcAcDB bdcacDAB bdcccBCD bdcccDBC adbccBDA cadccDAC bdaccDBA dabccDBA
    abdccBAD abdccADB cdaccDAC bdcccBDC dbaccDBA abdccABD cdcD bcdcDB bdcacADB abcdcDBA
    abdccBDA bdaccADB bdaccDAB badccADB cc dccD cdccDC bccB bdccDB bcdccDCB accA adccDA
    acdccDCA abccBA abdccDBA abcdccDCBA"
  size := 85
  edges := pathWeights% "
    0,55,82972 0,61,100000 1,55,50000 1,58,50000 2,55,50000 2,58,50000 3,22,100000
    3,56,59510 4,55,28028 4,57,51037 5,27,33647 5,57,100000 6,28,37725 6,58,37145
    7,33,19591 7,59,38035 8,33,38035 8,59,19591 9,36,44788 9,60,100000 10,61,49999
    10,64,49999 11,61,50000 11,64,50000 12,61,100000 12,63,95891 13,37,49999 13,62,50000
    14,37,49999 14,62,50000 15,22,66352 15,62,58012 16,62,4108 16,63,100000 17,38,100000
    17,63,17027 18,28,25000 18,64,25000 19,28,25000 19,64,25000 20,40,40489 20,65,61117
    21,64,38417 21,66,57285 23,25,50000 23,26,49999 24,25,50000 24,26,49999 25,56,27599
    26,35,100000 27,43,100000 29,31,24999 29,32,24999 30,31,24999 30,32,24999 31,58,37724
    32,64,37145 33,54,39185 34,49,54770 34,53,26452 35,44,42427 36,44,100000 37,51,38882
    38,43,100000 39,45,72400 39,53,24549 40,45,100000 41,46,100000 41,51,41987
    42,46,100000 42,54,25709 47,55,48962 47,56,100000 47,57,29543 48,58,100000 48,59,55211
    48,60,100000 49,52,34364 49,59,60814 50,64,42714 50,65,100000 50,66,61582 51,65,100000
    52,53,45229 52,54,23928"
  labels := 66646564636162616058595857555655
  steps := 66

private theorem localC_valid : localC.valid 2 29 = true := by decide +kernel

private def localD : Network where
  words := pathNumbers% "
    adAd bdBd cdCd dadA cddaCA cddbCB bcdCdB bdcdCB bacAddCB bcdBdbCB bcddaCAB abdBdA
    acdCdA adbdBA adcdCA caddCA abcBddCA acddAC acdddCDA abcdCdBA abdcdCBA bacddCBA
    abcddBCA bcBddbCB cadAdaCA abdAdB abAdadAB abAddB abddAB bddcdCBD bdddcBCD bddcdBCD
    bdddBD bacdAdCB bcdadCAB abcdBdCA acdddADC acddAdCD acdddACD acdddCAD bacddACB
    bcaddCAB bacddCAB dd cddC bddB bcddCB addA acddCA abddBA abcddCBA"
  size := 64
  edges := pathWeights% "
    0,43,50000 0,47,50000 1,43,100000 1,45,100000 2,43,100000 2,44,100000 3,43,50000
    3,47,50000 4,24,100000 4,44,100000 5,23,100000 5,44,100000 6,45,50000 6,46,50000
    7,45,50000 7,46,50000 8,33,50000 8,46,50000 9,23,100000 9,46,100000 10,34,50000
    10,46,50000 11,47,49999 11,49,50000 12,47,50000 12,48,50000 13,47,49999 13,49,50000
    14,47,50000 14,48,50000 15,24,100000 15,48,100000 16,35,100000 16,48,100000
    17,36,50000 17,37,50000 18,39,100000 18,48,100000 19,49,50000 19,50,50000 20,49,50000
    20,50,50000 21,42,46271 21,50,46271 22,35,100000 22,50,100000 25,27,50000 25,28,50000
    26,27,50000 26,28,50000 27,45,53728 28,49,53728 29,31,50000 29,32,50000 30,31,50000
    30,32,50000 32,45,100000 33,40,50000 34,41,49999 36,38,50000 37,38,50000 38,39,100000
    40,42,50000 41,42,50000"
  labels := 50504949484847474646454544444343
  steps := 50

private theorem localD_valid : localD.valid 3 29 = true := by decide +kernel
def globalBill : Bill := totalA.bill ++ totalB.bill ++ totalC.bill ++ totalD.bill
private theorem fits_total : Billing.fits parity globalBill = true := by decide +kernel
private theorem fits_A : Billing.fits position localA.bill = true ∧
    localA.bill.all (fun a => withinCells 0 a.1) = true := by decide +kernel
private theorem fits_B : Billing.fits position localB.bill = true ∧
    localB.bill.all (fun a => withinCells 1 a.1) = true := by decide +kernel
private theorem fits_C : Billing.fits position localC.bill = true ∧
    localC.bill.all (fun a => withinCells 2 a.1) = true := by decide +kernel
private theorem fits_D : Billing.fits position localD.bill = true ∧
    localD.bill.all (fun a => withinCells 3 a.1) = true := by decide +kernel

end Certificates

/-- Only squares in two cells are needed to price a single link.
The estimate allows the full noncommuting fine field. -/
theorem dispersion_local (U : Field (doubleIndex n)) (l : Link 4 n) :
    1-‖mean U l‖^2 ≤ 29/50 * ∑ p ∈ near l, plaquetteAction p U := by
  obtain ⟨x,μ⟩ := l
  fin_cases μ
  · exact local_bound U x localA_valid fits_A
  · exact local_bound U x localB_valid fits_B
  · exact local_bound U x localC_valid fits_C
  · exact local_bound U x localD_valid fits_D

/-- Jointly charging all coarse links with their full multiplicities.
The factor is independent of the side and of all gauge choices. -/
theorem dispersion_total (U : Field (doubleIndex n)) :
    ∑ l, (1-‖mean U l‖^2) ≤ 57/25 * totalAction (doubleIndex n) U := by
  have hc (x : Site 4 n) :
      ∑ μ, (1-‖mean U (x,μ)‖^2) ≤ 114 / 5000000 * cost globalBill (tileAction U x) := by
    rw [Fin.sum_univ_four]
    simp only [globalBill,cost_append,mul_add]
    have h := add_le_add (add_le_add (add_le_add (Network.charge totalA_valid U x)
      (Network.charge totalB_valid U x)) (Network.charge totalC_valid U x))
      (Network.charge totalD_valid U x)
    push_cast at h
    exact h
  have h := sum_le_sum (s := univ) (fun x _ => hc x)
  rw [← mul_sum] at h
  rw [Fintype.sum_prod_type]
  linarith only [h,cost_total U _ fits_total]

end Mettapedia.QuantumTheory.YangMills.WilsonPathDispersion
