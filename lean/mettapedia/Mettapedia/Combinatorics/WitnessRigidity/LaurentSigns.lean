import Mettapedia.Combinatorics.WitnessRigidity.LaurentFront

/-!
# Opposite leading signs in a dependence

After the coefficient shifts have been absorbed into the exponents,
every row belongs to an equality hyperplane between a positive and
a negative index. Zero coefficients cause no difficulty.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open AddMonoidAlgebra Finset

variable {Γ I : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

structure Law (c : I → Pol Γ) : Prop where
  valid : ∀ i, Ground (c i)
  nontrivial : ∃ i, c i ≠ 0

def pos (c : I → Pol Γ) (i : I) := 0 < (c i).coeff 0
def neg (c : I → Pol Γ) (i : I) := (c i).coeff 0 < 0

variable [Fintype I] {c : I → Pol Γ}

def Solves (c : I → Pol Γ) (u : I → Γ) := ∑ i, c i * X (u i) = 0

omit [IsOrderedAddMonoid Γ] [AddCommGroup Γ] [LinearOrder Γ] in
theorem both_signs (f : I → ℚ) (z : ∑ i, f i = 0) (nz : ∃ i, f i ≠ 0) :
    (∃ i, 0 < f i) ∧ (∃ i, f i < 0) := by
  obtain ⟨i,hi⟩ := nz
  constructor
  · by_contra! h
    exact hi ((sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp z i (mem_univ i))
  · by_contra! h
    exact hi ((sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp z i (mem_univ i))

theorem Law.cross (law : Law c) {u : I → Γ} (sol : Solves c u) :
    ∃ i j, pos c i ∧ neg c j ∧ u i = u j := by
  classical
  let s := univ.filter fun i => c i ≠ 0
  have ne : s.Nonempty := by
    obtain ⟨i,hi⟩ := law.nontrivial
    exact ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨i,hi,lo⟩ := exists_min_image s u ne
  let f (k : I) := (c k * X (u k)).coeff (u i)
  have z : ∑ k, f k = 0 := by
    simpa [f, coeff_sum, Finsupp.finsetSum_apply] using
      congrArg (fun p : Pol Γ => p.coeff (u i)) sol
  have nz : f i ≠ 0 := by
    simpa only [f, translate, sub_self] using
      (law.valid i).at_start (mem_filter.mp hi).2
  have atMin (k : I) (hn : f k ≠ 0) : u k = u i ∧ f k = (c k).coeff 0 := by
    have mem : k ∈ s := mem_filter.mpr ⟨mem_univ _, fun e => hn (by simp [f,e])⟩
    have eq := (lo k mem).eq_or_lt.resolve_right fun lt => hn ((law.valid k).before lt)
    exact ⟨eq.symm, by simp only [f, translate, eq, sub_self]⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := both_signs f z ⟨i,nz⟩
  obtain ⟨ea,pa⟩ := atMin a ha.ne'
  obtain ⟨eb,pb⟩ := atMin b hb.ne
  exact ⟨a,b,ha.trans_eq pa, pb.symm.trans_lt hb, ea.trans eb.symm⟩

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem Solves.move {u : I → Γ} (sol : Solves c u) (a : Γ) :
    Solves c (fun i => u i - a) := by
  unfold Solves at *
  simp only [sub_eq_add_neg, X_add, ← mul_assoc, ← sum_mul, sol, zero_mul]

theorem standardize {R : Type*} {p : I → Pol Γ} {U : R → I → Γ}
    (h : ∀ r, Solves p (U r)) (ne : ∃ i, p i ≠ 0) :
    ∃ (c : I → Pol Γ) (a : I → Γ), Law c ∧
      ∀ r, Solves c (fun i => U r i + a i) := by
  choose a ha using fun i => normalize (p i)
  obtain ⟨i, hi⟩ := ne
  refine ⟨fun j => p j * X (-a j), a, ⟨ha, i, mul_ne_zero hi (X_ne _)⟩, fun r => ?_⟩
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (h r)
  dsimp only
  rw [mul_assoc, ← X_add, add_comm (U r j), neg_add_cancel_left]

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
