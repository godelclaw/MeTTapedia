import MettapediaFourColor.MiddleFrontierWitness
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The original middle relation on its actual boundary cycle

Every proper zero-sum word integrates to a proper colouring of the cycle.
Thus a closed middle predicate has an exact graph-colouring interpretation,
retaining the same word as a joint observation.
-/

namespace FourColor.FanMiddleCycle

open Color SimpleGraph MiddleFrontierWitness

def graph (r : ℕ) := cycleGraph (r + 3)
def ring (r : ℕ) : List (Fin (r + 3)) := List.ofFn id

theorem successor_adj (r : ℕ) (i : Fin (r + 3)) : (graph r).Adj i (i + 1) := by
  change i-(i + 1)=1 ∨ (i + 1)-i=1
  exact Or.inr (by simp)

theorem trace_get (r : ℕ) (c : Fin (r + 3) → Color) (i : Fin (r + 3)) :
    (trace (List.ofFn c))[i.val]'(by
      simpa only [length_trace,List.length_ofFn] using i.isLt) = c i+c (i + 1) := by
  simp only [trace_eq_zipWith,List.getElem_zipWith,List.getElem_ofFn,
    List.getElem_rotate,List.length_ofFn]
  congr 2

def coloring (r : ℕ) (c : Fin (r + 3) → Color)
    (proper : ∀ i, c i ≠ c (i + 1)) : (graph r).Coloring Color :=
  .mk c (by
    intro i j edge
    change i-j=1 ∨ j-i=1 at edge
    rcases edge with eq | eq
    · have e : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp eq
      simpa only [e] using (proper j).symm
    · have e : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp eq
      simpa only [e] using proper i)

/-- Integrating a word supplies a whole proper cycle colouring. -/
theorem from_trace (r : ℕ) (et : List Color) (len : et.length = r + 3)
    (nz : (0 : Color) ∉ et) (sum : et.sum = 0) :
    ∃ C : (graph r).Coloring Color, et = trace (List.ofFn C) := by
  let cs := untrace 0 et
  have length : cs.length = r + 3 := by
    have h := congrArg List.length (trace_untrace 0 sum)
    simpa only [length_trace,len] using h
  let c : Fin (r + 3) → Color := fun i => cs[i.val]'(by rw [length]; exact i.isLt)
  have values : List.ofFn c = cs := by
    apply List.ext_getElem
    · simp [length]
    · intro i hi hj
      simp only [List.getElem_ofFn,c]
  have word : trace (List.ofFn c) = et := by
    rw [values]
    exact trace_untrace 0 sum
  have proper (i : Fin (r + 3)) : c i ≠ c (i + 1) := by
    intro equal
    have zeroIn : (0 : Color) ∈ trace (List.ofFn c) := by
      have mem := List.getElem_mem (l := trace (List.ofFn c))
        (n := i.val) (by simpa only [length_trace,List.length_ofFn] using i.isLt)
      simpa only [trace_get,equal,Color.add_self] using mem
    exact nz (word ▸ zeroIn)
  exact ⟨coloring r c proper,word.symm⟩

/-- The observed cycle predicate is exactly the original relation. -/
theorem observed_eq (r : ℕ) (P : List Color → Prop)
    (domain : ∀ et, P et → et.length = r + 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0) :
    Observed (graph r) (fun k => P (trace (List.ofFn k))) (ring r) = P := by
  funext et
  apply propext
  constructor
  · rintro ⟨k,hk,rfl⟩
    simpa only [ring,List.map_ofFn,Function.comp_def,id_eq] using hk
  · intro hp
    obtain ⟨len,nz,sum⟩ := domain et hp
    obtain ⟨k,word⟩ := from_trace r et len nz sum
    refine ⟨k,?_,?_⟩
    · change P (trace (List.ofFn k))
      rw [← word]
      exact hp
    · simpa only [ring,List.map_ofFn,Function.comp_def,id_eq] using word

theorem ring_chain (r : ℕ) : (ring r ++ [0]).IsChain (graph r).Adj := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have left : i < r + 3 := by
    simp only [List.length_append,ring,List.length_ofFn,List.length_singleton] at hi
    omega
  have at_left : (ring r ++ [0])[i]'(by
      simpa only [List.length_append,ring,List.length_ofFn,List.length_singleton]
        using Nat.lt_succ_of_lt left) =
      (⟨i,left⟩ : Fin (r + 3)) := by
    rw [List.getElem_append_left (by simpa only [ring,List.length_ofFn] using left)]
    simp only [ring,List.getElem_ofFn,id_eq]
  rw [at_left]
  by_cases next : i + 1 < r + 3
  · have at_next : (ring r ++ [0])[i + 1]'hi = (⟨i + 1,next⟩ : Fin (r + 3)) := by
      rw [List.getElem_append_left (by simpa only [ring,List.length_ofFn] using next)]
      simp only [ring,List.getElem_ofFn,id_eq]
    rw [at_next]
    have eq : (⟨i,left⟩ : Fin (r + 3))+1 = ⟨i + 1,next⟩ := by
      apply Fin.ext
      simp [Fin.val_add,Nat.mod_eq_of_lt next,
        Nat.mod_eq_of_lt (show 1 < r + 3 by omega)]
    rw [← eq]
    exact successor_adj _ _
  · have last : i + 1 = r + 3 := by omega
    have at_next : (ring r ++ [0])[i + 1]'hi = 0 := by
      rw [List.getElem_append_right (by simp only [ring,List.length_ofFn]; omega)]
      simp only [ring,List.length_ofFn,last,Nat.sub_self,List.getElem_cons_zero]
    rw [at_next]
    have eq : (⟨i,left⟩ : Fin (r + 3))+1 = 0 := by
      apply Fin.ext
      simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < r + 3 by omega),last]
    rw [← eq]
    exact successor_adj _ _

end FourColor.FanMiddleCycle
