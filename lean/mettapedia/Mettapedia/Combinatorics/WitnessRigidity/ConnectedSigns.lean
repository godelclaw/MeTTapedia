import Mettapedia.Combinatorics.WitnessRigidity.SignGraph

/-!
# When the sign code is just binary affine interpolation

Join Boolean inputs by one-coordinate edges on which all legal
readings stay Boolean. Each reading then has a fixed binary slope
per direction on every connected component.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace SignCode

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {g : Finset ι → K} {v : Live g → B} {x : Finset ι}

def Safe (g : Finset ι → K) (x : Finset ι) :=
  ∀ h : Finset ι → K, LinearForm h →
    (∀ y : Live g, h y = 0 ∨ h y = 1) → h x = 0 ∨ h x = 1

/-- Connectivity of the support inside the larger allowed graph,
expressed by the absence of a two-colouring separating two witnesses. -/
def Connected (g : Finset ι → K) :=
  ∀ c : Finset ι → B,
    (∀ z i, Safe g z → Safe g (insert i z) → c (insert i z) = c z) →
    ∀ x y : Live g, c x = c y

def Binary (v : Live g → B) :=
  ∃ (a : B) (b : ι → B), ∀ x : Live g, v x = a + ∑ i ∈ x.val, b i

omit [DecidableEq ι] in
theorem safe_point (x : Live g) : Safe g x.val := fun _ _ h => h x

theorem safe_hull [Fintype ι]
    (h : ∀ u : Finset ι → K, Cost u 2 → (∀ y : Live g, u y = 0) → u x = 0) :
    Safe g x := by
  intro u l b
  have e := h _ (l.cost.mul (l.sub (LinearForm.const 1)).cost) (by
    intro y
    rcases b y with t|t <;> simp [t])
  simpa [sub_eq_zero] using e

def indexBit [DecidableEq K] (a : K) : B := if a = 0 then 0 else 1

theorem slope_binary [DecidableEq K] {h : Finset ι → K} {i : ι}
    (l : LinearForm h) (n : i ∉ x) (a : h x = 0 ∨ h x = 1)
    (b : h (insert i x) = 0 ∨ h (insert i x) = 1) :
    indexBit (h (insert i x)) = indexBit (h x) + indexBit (slope h i) := by
  have e : slope h i = 0 ↔ h (insert i x) = h x := by rw [l.step n]; simp
  simp only [indexBit,e]
  rcases a with t|t <;> rcases b with u|u <;> simp [t,u]
  decide

theorem legal_binary (conn : Connected g) (e : v ∈ library g) : Binary v := by
  classical
  obtain ⟨h,l,t⟩ := e
  have hb (x : Live g) : h x = 0 ∨ h x = 1 := by rw [t]; unfold liftBit; split <;> simp
  let b := fun i => indexBit (slope h i)
  let c (z : Finset ι) := indexBit (h z) - ∑ i ∈ z, b i
  have step (z : Finset ι) (i : ι) (u : Safe g z) (w : Safe g (insert i z)) :
      c (insert i z) = c z := by
    by_cases n : i ∈ z
    · rw [insert_eq_of_mem n]
    unfold c
    rw [slope_binary l n (u h l hb) (w h l hb),sum_insert n]
    unfold b
    ring
  by_cases a : Nonempty (Live g)
  · obtain ⟨y⟩ := a
    refine ⟨c y,b,?_⟩
    intro x
    rw [← conn c step x y]
    unfold c
    rw [sub_add_cancel,t]
    rcases bit_cases (v x) with u|u <;> simp [u,indexBit,liftBit]
  exact ⟨0,b,fun y => (a ⟨y⟩).elim⟩


omit [DecidableEq ι] in
theorem binary_add {w : Live g → B} (h : Binary v) (k : Binary w) : Binary (v+w) := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨c,d,u⟩ := k
  exact ⟨a+c,fun i => b i+d i,fun x => by
    rw [Pi.add_apply,t,u,sum_add_distrib]
    ring⟩

omit [DecidableEq ι] in
theorem span_binary_of (b : ∀ u ∈ library g, Binary u) (e : v ∈ Submodule.span B (library g)) :
    Binary v := by
  have z : Binary (0 : Live g → B) := ⟨0,fun _ => 0,by simp⟩
  induction e using Submodule.span_induction with
  | mem u l => exact b u l
  | zero => exact z
  | add _ _ _ _ s t => exact binary_add s t
  | smul a _ _ s =>
    rcases bit_cases a with h|h
    · simpa only [h,zero_smul] using z
    simpa only [h,one_smul] using s

theorem span_binary (conn : Connected g) (e : v ∈ Submodule.span B (library g)) :
    Binary v :=
  span_binary_of (fun _ => legal_binary conn) e

variable [Fintype ι] [DecidableEq K]

omit [DecidableEq K] in
theorem binary_mem (h : Binary v) : v ∈ Submodule.span B (library g) := by
  obtain ⟨a,b,t⟩ := h
  have e : v = (fun _ => a) + ∑ i, b i • (fun x : Live g => bit B i x.val) := by
    funext x
    rw [Pi.add_apply,Finset.sum_apply,t]
    simp [Pi.smul_apply,bit,mul_ite]
  rw [e]
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,LinearForm.const (liftBit K a),fun _ => rfl⟩
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (coords i)))

theorem connected_iff (conn : Connected g) :
    Checks (library g) v ↔ Binary v := by
  rw [checks_iff]
  exact ⟨span_binary conn,binary_mem⟩

/-- Each extra bit is either a pin or an unmodified input bit. -/
def copies (g : Finset ι → K) (a : B) (b : ι → B) : Option ι → Live g → B
  | none => fun _ => a
  | some i => fun x => b i * bit B i x.val

omit [Fintype ι] [DecidableEq K] in
theorem copy_legal (a : B) (b : ι → B) (i : Option ι) : copies g a b i ∈ library g := by
  cases i with
  | none => exact ⟨_,LinearForm.const (liftBit K a),fun _ => rfl⟩
  | some i =>
    rcases bit_cases (b i) with e|e
    · exact ⟨_,LinearForm.const (0:K),by simp [e,copies,liftBit]⟩
    simpa [copies,e] using (coords (g := g) i)

theorem copy_iff (conn : Connected g) (odd : (2:K) ≠ 0) (s : Signed g) :
    Checks (library g) (target g) ↔
      ∃ (a : B) (b : ι → B), Realizes g (graph (copies g a b)) Finset.toLeft
        (word (copies g a b)) := by
  refine ⟨?_,fun ⟨_,_,r⟩ => r.checks odd⟩
  intro h
  obtain ⟨a,b,t⟩ := span_binary conn ((Submodule.span _ _).sub_mem
    (checks_iff.mp h) parity_mem)
  refine ⟨a,b,realize odd s (copy_legal a b) ?_⟩
  funext x
  rw [t,Finset.sum_apply,Fintype.sum_option]
  simp [copies,bit,mul_ite]

end SignCode

end Mettapedia.Combinatorics.WitnessRigidity
