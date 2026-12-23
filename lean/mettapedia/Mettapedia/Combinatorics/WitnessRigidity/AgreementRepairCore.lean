import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCost

/-!
# An exact common portion may use separate matchings for the different readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
/-- No normalized solution can be supported anywhere inside these supports. -/
def Blocked (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ) : Prop :=
  ∀ r s, Law r → Law s → Uses p r → Uses q s → ¬ Exact f g r s

/-- Two retained subpopulations. The same mass is kept on each side. -/
structure Core (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ)
    (r : X → ℝ) (s : Y → ℝ) (a : ℝ) : Prop where
  l : ∀ i, 0 ≤ r i ∧ r i ≤ p i
  rgt : ∀ j, 0 ≤ s j ∧ s j ≤ q j
  total₁ : ∑ i, r i = a
  total₂ : ∑ j, s j = a
  agree : Exact f g r s

variable {a : ℝ}

omit [Fintype I] in
theorem Exact.scale (h : Exact f g p q) (b : ℝ) : Exact f g (b • p) (b • q) := by
  intro i t
  simpa [ObservationLaw.mass,mul_sum,mul_ite] using congrArg (b * ·) (h i t)

omit [Fintype I] in
theorem Core.whole (hp : Law p) (hq : Law q) (h : Exact f g p q) :
    Core f g p q p q 1 :=
  ⟨fun i => ⟨hp.nn i,le_rfl⟩,fun i => ⟨hq.nn i,le_rfl⟩,hp.total,hq.total,h⟩

omit [Fintype I] in
theorem Core.empty (hp : Law p) (hq : Law q) (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) :
    Core f g p q 0 0 0 :=
  ⟨fun i => ⟨le_rfl,hp.nn i⟩,fun i => ⟨le_rfl,hq.nn i⟩,by simp,by simp,
    fun _ _ => by simp [ObservationLaw.mass]⟩

omit [Fintype I] in
theorem Core.normalize (h : Core f g p q r s a) (ha : 0 < a) :
    Law (a⁻¹ • r) ∧ Law (a⁻¹ • s) ∧ Uses p (a⁻¹ • r) ∧ Uses q (a⁻¹ • s) ∧
      Exact f g (a⁻¹ • r) (a⁻¹ • s) := by
  refine ⟨⟨fun i => mul_nonneg (by positivity) (h.l i).1,?_⟩,
    ⟨fun i => mul_nonneg (by positivity) (h.rgt i).1,?_⟩,?_,?_,h.agree.scale _⟩
  · simp [← mul_sum,h.total₁,ha.ne']
  · simp [← mul_sum,h.total₂,ha.ne']
  · intro i hi
    have hz := le_antisymm ((h.l i).2.trans_eq hi) (h.l i).1
    simp [hz]
  intro j hj
  have hz := le_antisymm ((h.rgt j).2.trans_eq hj) (h.rgt j).1
  simp [hz]

omit [Fintype I] in
theorem Blocked.zero (h : Blocked f g p q) (hc : Core f g p q r s a) : a = 0 := by
  have hh : 0 ≤ a := hc.total₁ ▸ sum_nonneg (s := univ) (fun i _ => (hc.l i).1)
  apply le_antisymm _ hh
  by_contra! ha
  obtain ⟨hr,hs,hpr,hqs,he⟩ := hc.normalize ha
  exact h _ _ hr hs hpr hqs he

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
