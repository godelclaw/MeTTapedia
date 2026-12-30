import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLoss

/-!
# The two opposite rate comparisons on balanced transitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {I : Type*}

def Balanced (S : Finset I) (x y : I → X) :=
  ∀ a, (S.filter (fun i => x i = a)).card = (S.filter (fun i => y i = a)).card

def profile (x : Fin n → X) (a : X) : Fin (n+1) :=
  ⟨(univ.filter (fun i => x i = a)).card,
    Nat.lt_succ_of_le (by simpa using card_le_univ (univ.filter (fun i => x i = a)))⟩

theorem profile_eq {x y : Fin n → X} :
    profile x = profile y ↔ Balanced univ x y := by
  constructor
  · intro h a
    exact congrArg Fin.val (congrFun h a)
  exact fun h => funext (fun a => Fin.ext (h a))

variable [Fintype X]

theorem Balanced.sum {S : Finset I} {x y : I → X} (h : Balanced S x y)
    (f : X → ℝ) : ∑ i ∈ S, f (x i) = ∑ i ∈ S, f (y i) := by
  have he (z : I → X) : ∑ i ∈ S, f (z i) =
      ∑ a : X, ((S.filter (fun i => z i = a)).card : ℝ) * f a := by
    rw [← sum_fiberwise S z]
    refine sum_congr rfl fun a _ => ?_
    have hh := sum_congr (s₁ := S.filter (fun i => z i = a)) (s₂ := S.filter (fun i => z i = a))
      (f := fun i => f (z i)) (g := fun _ => f a) rfl
      (fun i hi => congrArg f (mem_filter.mp hi).2)
    rw [hh,sum_const,nsmul_eq_mul]
  rw [he x,he y]
  exact sum_congr rfl fun a _ => by rw [h a]

variable {T : X → X → Prop} {p : X → X → ℝ}

def Refines (R : X → X → Prop) (c : X → X → ℝ) (T : X → X → Prop) (p : X → X → ℝ) :=
  ∀ (n : ℕ) (x y : Fin n → X), Balanced univ x y →
    Dangerous R c (Fin n) x y → Dangerous T p (Fin n) x y

theorem Refines.count (h : Refines R c T p) (n : ℕ) :
    cost R c n ≤ (n+1)^Fintype.card X * cost T p n := by
  obtain ⟨f,hf⟩ := realize (Dangerous T p (Fin n))
  have hg : Proper (Dangerous R c (Fin n)) (fun x => (profile x,f x)) := by
    intro x y he hh
    obtain ⟨hu,hv⟩ := Prod.mk.inj hh
    exact hf _ _ (h _ _ _ (profile_eq.mp hu) he) hv
  simpa [cost] using upper hg

theorem Refines.size (h : Refines R c T p) (n : ℕ) :
    alpha T p n ≤ (n+1)^Fintype.card X * alpha R c n := by
  obtain ⟨S,hs,es⟩ := maximal T p n
  have he := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := profile) (fun _ _ => mem_univ _)
  have hg (k) : Stable R c (S.filter (fun x => profile x = k)) := by
    intro x hx y hy hr
    obtain ⟨hu,hx⟩ := mem_filter.mp hx
    obtain ⟨hv,hy⟩ := mem_filter.mp hy
    exact hs x hu y hv (h _ _ _ (profile_eq.mp (hx.trans hy.symm)) hr)
  have hh := he.le.trans (sum_le_sum fun k _ => (hg k).le)
  simpa [es] using hh

theorem Refines.rates {r s u v : ℝ} (h : Refines R c T p) (hp : Normal p)
    (hr : Rate (cost R c) r) (hs : Rate (cost T p) s)
    (hu : Envelope (alpha R c) u) (hv : Envelope (alpha T p) v) : r ≤ s ∧ v ≤ u :=
  ⟨hr.compare hs hp _ h.count,alpha_compare hv hu hp _ h.size⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
