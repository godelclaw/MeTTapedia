import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalFamily

/-!
# Exactly when all local statistics determine a task
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}
variable {A : Type*} {k : ℕ}

def table (k : ℕ) (R : (I → Bool) → A) := fun t : A → QueryTree I Bool ℤ k => score R t

theorem same_table {R S : (I → Bool) → A} :
    table k R = table k S ↔ Same k R S :=
  ⟨fun h t => congrFun h t,fun h => funext h⟩

theorem determine (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d)
    (hcf : Faced f d) (hcg : Faced g d) (hd : 0 < d) (hn : d < Fintype.card I)
    (hk : 2*k + d = Fintype.card I) :
    (table k f = table k g ↔ f = g) ∧
    (table k (observed f d) = table k (observed g d) ↔ f = g) ∧
    (table (k+d) (multiplicity f d) = table (k+d) (multiplicity g d) ↔ f = g) := by
  by_cases he : f = g
  · subst g
    simp
  obtain ⟨j,hj,hv,hw⟩ := thresholds hp hf hg hcf hcg hd hn he
  have heq : j = k := by omega
  subst j
  have hh := joint_threshold hp hf hg hcf hcg hd hk hv
  simp only [same_table,he,hv.2,hw.2,hh.2,and_self]

/-- Every statistic of a task factors through its table on the promised class.
The extension off the image uses choice and carries no running-time guarantee. -/
theorem through_table {B : Type*} [Nonempty B] (hp : Alternates p)
    (hd : 0 < d) (hn : d < Fintype.card I) (hk : 2*k + d = Fintype.card I)
    (stat : ((I → Bool) → Bool) → B) :
    ∃ read : ((Bool × ℕ → QueryTree I Bool ℤ k) → ℤ) → B,
      ∀ u, Extremal p u d → Faced u d → read (table k (observed u d)) = stat u := by
  let T := {u // Extremal p u d ∧ Faced u d}
  let names := fun u : T => table k (observed u.val d)
  have he : Function.Injective names := by
    intro u v h
    exact Subtype.ext ((determine hp u.property.1 v.property.1
      u.property.2 v.property.2 hd hn hk).2.1.mp h)
  by_cases h : Nonempty T
  · refine ⟨fun t => stat (Function.invFun names t).val,fun u hu hc => ?_⟩
    exact congrArg (fun w : T => stat w.val) (Function.leftInverse_invFun he ⟨u,hu,hc⟩)
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨fun _ => b,fun u hu hc => (h ⟨⟨u,hu,hc⟩⟩).elim⟩

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
