import Mettapedia.Combinatorics.WitnessRigidity.DisplacementPrices

/-!
# Keeping the whole partition inside each polar kernel

At each context we compare the induced partitions up to a change
of input names. The renaming may depend on the context.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset

variable {X Y : Type*} [Zero Y] {H : X → X → Y} {f g : X → Y}

def Equivalent (H : X → X → Y) (f g : X → Y) (v : X) :=
  ∃ e : X → X, Function.Involutive e ∧
    (∀ x, H v (e x) = 0 ↔ H v x = 0) ∧
    ∀ x y, H v x = 0 → H v y = 0 → (f (e x) = f (e y) ↔ g x = g y)

theorem repeat_equivalent (h : ∀ v, Equivalent H f g v) (n : ℕ) (v : Fin n → X) :
    Equivalent (fun a b j => H (a j) (b j)) (copies n f) (copies n g) v := by
  choose e invol keep eq using h
  refine ⟨fun x j => e (v j) (x j), fun x => funext (fun j => invol (v j) (x j)),?_,?_⟩
  · intro x
    exact ⟨fun u => funext (fun j => (keep (v j) (x j)).mp (congrFun u j)),
      fun u => funext (fun j => (keep (v j) (x j)).mpr (congrFun u j))⟩
  intro x y a b
  have t (j) := eq (v j) (x j) (y j) (congrFun a j) (congrFun b j)
  exact ⟨fun u => funext (fun j => (t j).mp (congrFun u j)),
    fun u => funext (fun j => (t j).mpr (congrFun u j))⟩

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]

theorem scalar_cancel {t : K} (h : t ≠ 0) {x y : V} (e : t • x = t • y) : x = y := by
  have a := congrArg (fun z => t⁻¹ • z) e
  simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using a

omit [AddCommGroup Y] in
theorem reveal_fibres [DecidableEq K] {f : V → Y} {x y : V × K} :
    reveal K f x = reveal K f y ↔
      x.2 = y.2 ∧ (if x.2 = 0 then f x.1 = f y.1 else x.1 = y.1) := by
  classical
  by_cases a : x.2 = y.2
  · by_cases b : y.2 = 0
    · simp [reveal,a,b]
    simp only [reveal,Prod.mk.injEq,a,b,ite_false,true_and]
    exact ⟨fun h => scalar_cancel b h.2,fun e => ⟨congrArg _ e,congrArg _ e⟩⟩
  simp [reveal,a]

/-- At nonzero control the input is recoverable. At zero control use the given renaming. -/
theorem reveal_equivalent {f g : V → Y} {H : V → V → Y}
    (e : V → V) (inv : Function.Involutive e) (read : ∀ x, f (e x) = g x)
    (v : V × K) (all : ∀ x, H v.1 x = 0) (zero : v.2 = 0) :
    Equivalent (augmented H) (reveal K f) (reveal K g) v := by
  classical
  let d (x : V × K) := (if x.2 = 0 then e x.1 else x.1,x.2)
  refine ⟨d,?_,?_,?_⟩
  · rintro ⟨x,t⟩
    by_cases h : t = 0 <;> simp [d,h,inv x]
  · intro x
    simp [augmented,all,d,zero]
  intro x y _ _
  rw [reveal_fibres,reveal_fibres]
  by_cases a : x.2 = y.2
  · by_cases b : y.2 = 0 <;> simp [d,a,b,read]
  simp [d,a]

theorem reveal_injective {f : V → Y} {H : V → V → Y} {v x y : V × K}
    (i : augmented H v x = 0) (j : augmented H v y = 0)
    (b : v.2 = 0 → ∀ u w, H v.1 u = 0 → H v.1 w = 0 → f u = f w → u = w)
    (r : reveal K f x = reveal K f y) : x = y := by
  have t : x.2 = y.2 := congrArg (fun a => a.2.1) r
  apply Prod.ext _ t
  by_cases a : v.2 = 0
  · exact b a x.1 y.1 (congrArg Prod.fst i) (congrArg Prod.fst j) (congrArg Prod.fst r)
  apply scalar_cancel a
  have k : v.2 • x.1 + x.2 • v.1 = v.2 • y.1 + y.2 • v.1 :=
    congrArg (fun a => a.2.2) (i.trans j.symm)
  rw [t] at k
  exact add_right_cancel k

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
