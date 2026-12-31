import MettapediaFourColor.LocalPortOrbitRead

/-!
# A successful exit carries one actual assignment

Prices live on the finite rim. The comparison and the strict gain
below count assignments on the original graph and use the same
class throughout, even at a rim with repeated vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pricing
open PlanarCuts.Measure

variable {W : Type} {H G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d : ℕ} [NeZero k] {z : Fin k → W} {f : Fin d → W} {a : Ink}
  {X : Set (Word k)} {w : Word k} {m : Fin k → Fin k} {t : Mask k}
  {cost : Word k → ℤ} {A : Window W k} {E : Patch k d}

def blank (E : Patch k d) : Set (Word k) :=
  {u | u 0 = 0 ∧ RimWord.Proper u ∧ ∀ c, ¬ E.accepts u c}

theorem visible_blank [Finite W] (real : Real E H G z f)
    (pl : PlanarCuts H z) (fail : Failure H G P) :
    visible ⟨H,z⟩ P ⊆ blank E := by
  have loc : Located H G E ⟨H,z⟩ := ⟨le_rfl,pl,_,real⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨ok,no⟩ := loc.unfilled fail hv
  exact ⟨ok.1,ok.2.1,no⟩

abbrev Mark (k d : ℕ) := Fin d × Site k d

def amount [Fintype W] [DecidableEq W] (P : (W → Ink) → Prop) (G : SimpleGraph W) (z : Fin k → W)
    (f : Fin d → W) (e : Mark k d) := Moment.count P G (f e.1) (paste z f e.2)

variable [Fintype W] [DecidableEq W] {I : Type} [Fintype I]

/-- Any signed linear comparison of openings can be proved at the
boundary. All the exposed vertices have their original names. -/
theorem comparison (real : Real E H G z f) (pl : PlanarCuts H z)
    (fail : Failure H G P) (e : I → Mark k d) (c : I → ℤ)
    (name : ∀ i, Named E z f (e i).1 (e i).2)
    (law : OrbitPrice (blank E) (fun u => ∑ i, c i * E.tickets (e i).1 (e i).2 u)) :
    0 ≤ ∑ i, c i * amount P G z f (e i) := by
  have h := on_window law (A := ⟨H,z⟩) pl fail.stable (visible_blank real pl fail)
  have pos : (0:ℤ) < 4^d := by positivity
  apply nonneg_of_mul_nonneg_right _ pos
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (c i), ← Finset.mul_sum]
  exact congrArg (c i * ·) (real.read_count fail.stable (name i))

def difference (E : Patch k d) (src : Mark k d) (e : I → Mark k d) (c : I → ℤ)
    (r : ℤ) (u : Word k) :=
  (∑ i, c i * E.tickets (e i).1 (e i).2 u) - r * E.tickets src.1 src.2 u

theorem gain (real : Real E H G z f) (pl : PlanarCuts H z)
    (st : Stable H P) (src : Mark k d) (e : I → Mark k d) (c : I → ℤ) (r : ℤ)
    (source : Named E z f src.1 src.2) (name : ∀ i, Named E z f (e i).1 (e i).2)
    (nn : ∀ i, 0 ≤ c i) (gain : ∑ i, c i < r)
    (law : OrbitPrice (blank E) (difference E src e c r))
    (start : Defect G (f src.1) (paste z f src.2) p) (mem : P p) :
    (∃ q, P q ∧ Vertex.Proper G q) ∨ ∃ i q,
      amount P G z f src < amount P G z f (e i) ∧
      Defect G (f (e i).1) (paste z f (e i).2) q ∧ P q := by
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · exact .inl done
  right
  have fail : Failure H G P := ⟨st, fun q h a => done ⟨q,h,a⟩⟩
  have pos : 0 < amount P G z f src := counted.mpr ⟨p,start,mem⟩
  let loc : Option I → Mark k d := fun j => j.elim src e
  let coeff : Option I → ℤ := fun j => j.elim (-r) c
  have identity : difference E src e c r =
      fun u => ∑ i, coeff i * E.tickets (loc i).1 (loc i).2 u := by
    funext u
    rw [Fintype.sum_option]
    simp [loc,coeff,difference,sub_eq_add_neg,add_comm]
  rw [identity] at law
  have h := comparison real pl fail loc coeff
    (by
      rintro (_|i)
      · exact source
      · exact name i) law
  rw [Fintype.sum_option] at h
  have le : r * amount P G z f src ≤ ∑ i, c i * amount P G z f (e i) := by
    simp [loc, coeff] at h
    omega
  have better : ∃ i, amount P G z f src < amount P G z f (e i) := by
    by_contra! no
    apply (not_lt_of_ge le)
    calc
      _ ≤ ∑ i, c i * amount P G z f src :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (no i) (nn i)
      _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_mul_of_pos_right gain pos
  obtain ⟨i,hi⟩ := better
  obtain ⟨q,hq,pq⟩ := counted.mp (pos.trans hi)
  exact ⟨i,q,hi,hq,pq⟩

end Pricing

end
end FourColor.Augment.Local.Port.Dual.Rolling
