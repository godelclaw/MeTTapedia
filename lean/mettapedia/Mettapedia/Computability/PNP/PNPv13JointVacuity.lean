import Mettapedia.Computability.PNP.PNPv13JointFair

/-!
# A sorted fair test with live conditioning forces the opposite prefix to be constant
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}
variable [LinearOrder (World j false)] [LinearOrder (World j true)]
variable {Γ : V13FiniteCoupling (E.World θ m t)}

omit [LinearOrder (World j false)] [LinearOrder (World j true)] in
theorem Phases.pressure {D : Request E θ m t} (h : Phases j Γ)
    (hh : D.Holds (flatten Γ)) (hp : ∀ z, 0 ≤ charge j D z)
    (z : World j false × World j true) (hz : 0 < flatten Γ (z.1.val,z.2.val)) :
    ¬ 0 < charge j D z := by
  intro hc
  have he : Joint (marginal j false) (marginal j true) (flatten Γ) := margins_iff.mp h
  have hu := (D.loss_iff he.nn).mpr hh
  rw [← he.trim_mean] at hu
  exact hu.not_gt (sum_pos' (fun a _ => mul_nonneg (he.trim_plan.nn a) (hp a))
    ⟨z,mem_univ _,mul_pos hz hc⟩)

theorem left_live (hJ : J.Nonempty) (h : Phases j Γ)
    (hs : ∀ γ d, Safe j (leftTest Y₀ Y₁ u v J γ d))
    (hf : ∀ γ, (leftTest Y₀ Y₁ u v J γ true).Holds (flatten Γ))
    {x y : E.World θ m t} (hp : 0 < flatten Γ (x,y)) (he : paired Y₀ Y₁ u v x y) :
    ∀ z, prefixAt j true Y₁ v z := by
  let s : World j false := ⟨x,(h.live hp).1⟩
  let t : World j true := ⟨y,(h.live hp).2⟩
  let a : E.gaugeAssignment J := fun i => E.gaugeValue x i.val
  have hx : prefixAt j false Y₀ u s := he.1
  have hy : prefixAt j true Y₁ v t := he.2
  have ha : gauge J a s.val := fun _ _ => rfl
  have hu : 0 < bias j false Y₀ u J a s := by simpa [bias,hx,bit,ha] using (fractional hJ).2
  rcases (left_exact hJ).mp hs with hc|⟨hr,_⟩
  · exact hc.resolve_right fun hn => hn _ hy
  have hn := (hr.one a).resolve_right (fun h => hu.not_ge (h _))
  exfalso
  refine h.pressure (hf a) ?_ (s,t) hp ?_
  · rw [left_charge]
    intro z
    unfold SortedBudget.gate
    split
    · exact hn _
    exact le_rfl
  · simpa [left_charge,SortedBudget.gate,hy] using hu

theorem right_live (hJ : J.Nonempty) (h : Phases j Γ)
    (hs : ∀ γ d, Safe j (rightTest Y₀ Y₁ u v J γ d))
    (hf : ∀ γ, (rightTest Y₀ Y₁ u v J γ true).Holds (flatten Γ))
    {x y : E.World θ m t} (hp : 0 < flatten Γ (x,y)) (he : paired Y₀ Y₁ u v x y) :
    ∀ z, prefixAt j false Y₀ u z := by
  let s : World j false := ⟨x,(h.live hp).1⟩
  let t : World j true := ⟨y,(h.live hp).2⟩
  let a : E.gaugeAssignment J := fun i => E.gaugeValue y i.val
  have hx : prefixAt j false Y₀ u s := he.1
  have hy : prefixAt j true Y₁ v t := he.2
  have ha : gauge J a t.val := fun _ _ => rfl
  have hu : 0 < bias j true Y₁ v J a t := by simpa [bias,hy,bit,ha] using (fractional hJ).2
  rcases (right_exact hJ).mp hs with hc|⟨hr,_⟩
  · exact hc.resolve_right fun hn => hn _ hx
  have hn := (hr.one a).resolve_right (fun h => hu.not_ge (h _))
  exfalso
  refine h.pressure (hf a) ?_ (s,t) hp ?_
  · rw [right_charge]
    intro z
    dsimp only [SortedBudget.gate]
    split
    · exact hn _
    exact le_rfl
  · simpa [right_charge,SortedBudget.gate,hx] using hu


end Mettapedia.Computability.PNP.V13Joint
