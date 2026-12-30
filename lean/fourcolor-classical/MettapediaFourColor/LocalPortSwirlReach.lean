import MettapediaFourColor.LocalPortSwirlBlock

/-!
# The twenty inputs are distinct and each is reached by actual switches
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


theorem next_time (t : Time) :
    raw (t+1) = after (tick t) ∘ (shift^[t.val / 4]) := by
  funext x
  fin_cases t <;> first | rfl | exact congrArg (before 0) (period x).symm

theorem rotate {p q : Pt → Ink} (e : ∀ ⦃H⦄, Bounds H → Solitary H Rim p q)
    (h : Bounds H) : Solitary H Rim (p ∘ shift) (q ∘ shift) := by
  have t := Spin.solitary_pull _ rim_shift (e h.backward)
  have inv : pull shift (pull shift.symm H) = H := by
    ext x y
    change H.Adj (shift.symm (shift x)) (shift.symm (shift y)) ↔ H.Adj x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [inv] at t
  exact t

theorem forward (h : Bounds H) (t : Time) : Solitary H Rim (raw t) (raw (t+1)) := by
  have step (n : ℕ) {K} (k : Bounds K) : Solitary K Rim
      (before (tick t) ∘ (shift^[n])) (after (tick t) ∘ (shift^[n])) := by
    induction n generalizing K with
    | zero => exact go k _
    | succ n ih => exact rotate (fun _ f => ih f) k
  rw [next_time]
  exact step _ h

theorem visit (h : Bounds H) (t : Time) :
    ReflTransGen (Solitary H Rim) (before 0) (raw t) := by
  have all (n : ℕ) (lt : n < 20) : ReflTransGen (Solitary H Rim) (before 0) (raw ⟨n,lt⟩) := by
    induction n with
    | zero =>
      simp only [Fin.isValue, Fin.zero_eta]
      exact .refl
    | succ n ih =>
      let a : Time := ⟨n,by omega⟩
      have eq : (⟨n+1,lt⟩ : Time) = a + 1 := by
        apply Fin.ext
        change n + 1 = (n + 1) % 20
        exact (Nat.mod_eq_of_lt lt).symm
      rw [eq]
      exact (ih a.isLt).tail (forward h a)
  exact all t.val t.isLt

theorem distinct_times : Function.Injective raw := by
  have read : ∀ t u, (∀ i, raw t (site i) = raw u (site i)) → t = u := by decide +kernel
  exact fun t u e => read _ _ (fun i => congrFun e _)

theorem orbit_exact (h : Bounds H) :
    ReflTransGen (Solitary H Rim) (before 0) p ↔ InOrbit p := by
  refine ⟨closed h,?_⟩
  rintro ⟨t,rfl⟩
  exact visit h t

theorem no_sum_from_orbit (c : Time → Trit) : ¬ Realised source (combine field c) :=
  no_realisation (F := field) (fun t => normalized_input (visit limits t)) c

end
end FourColor.Augment.Local.Port.Vertex.Swirl
