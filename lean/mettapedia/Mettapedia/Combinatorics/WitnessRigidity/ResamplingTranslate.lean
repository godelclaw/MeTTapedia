import Mettapedia.Combinatorics.WitnessRigidity.ResamplingCondition

/-!
# Paying for larger kernels on a translated set

For states in a single coset of V inside the ambient group, the sum
of the kernel sizes inside V is at most the number of orthogonal
pairs in V. Enlarging V to W costs the index, even if the states
themselves lie outside W.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [DecidableEq X] in
theorem fraction (h : Regular f H) {V W : Finset X} (v : GroupSet V) (w : GroupSet W)
    (sub : V ⊆ W) (x : X) :
    #V * #(ker H W x) ≤ #W * #(ker H V x) := by
  rw [← card_product,← smul_eq_mul,← sum_const]
  apply by_difference
  · intro p a
    obtain ⟨i,j⟩ := mem_product.mp a
    exact w.sub (sub i) (mem_filter.mp j).1
  intro p a q b e
  obtain ⟨i,j⟩ := mem_product.mp a
  obtain ⟨l,r⟩ := mem_product.mp b
  have eq : p.2-q.2 = p.1-q.1 := by linear_combination (norm := abel) -e
  exact mem_filter.mpr ⟨eq.symm ▸ v.sub i l,(mem_filter.mp ((h.space w x).sub j r)).2⟩

omit [DecidableEq X] in
theorem translate_sum (h : Regular f H) {A : Type*} {R : Finset A} {V : Finset X} (y : A → X)
    (inj : Set.InjOn y R) (sub : ∀ a ∈ R, ∀ b ∈ R, y a - y b ∈ V) :
    ∑ a ∈ R, #(ker H V (y a)) ≤ mass H V := by
  let T (v : X) := R.filter fun a => H v (y a) = 0
  have eq : ∑ a ∈ R, #(ker H V (y a)) = ∑ v ∈ V, #(T v) := by
    simp only [ker,T,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro a _
    rw [h.symm]
  rw [eq]
  apply sum_le_sum
  intro v _
  by_cases a : (T v).Nonempty
  · obtain ⟨b,hb⟩ := a
    obtain ⟨k,e⟩ := mem_filter.mp hb
    refine card_le_card_of_injOn (fun a => y a - y b) ?_ ?_
    · intro a ha
      obtain ⟨j,u⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨sub a j b k,by rw [h.sub,u,e,sub_self]⟩
    · intro c hc d hd eq
      exact inj (mem_filter.mp hc).1 (mem_filter.mp hd).1 (sub_left_inj.mp eq)
  · rw [not_nonempty_iff_eq_empty.mp a,card_empty]
    exact Nat.zero_le _

omit [DecidableEq X] in
theorem translate_code (h : Regular f H) {A : Type*} {R : Finset A} {V W : Finset X}
    (v : GroupSet V) (w : GroupSet W) (vw : V ⊆ W) (y : A → X)
    (inj : Set.InjOn y R) (sub : ∀ a ∈ R, ∀ b ∈ R, y a - y b ∈ V) :
    Code R (fun a => log (mass H V) + log #W - log #V - log #(ker H W (y a))) := by
  have i := h.mass_pos v
  have j := w.pos
  have k := v.pos
  apply (Code.ratio i (fun a _ => (h.space v (y a)).pos) (translate_sum h y inj sub)).mono
  intro a _
  have l := (h.space w (y a)).pos
  have r := (h.space v (y a)).pos
  have e := log_le_log (by positivity : 0 < (#V : ℝ) * #(ker H W (y a)))
    (show _ ≤ (#W : ℝ) * #(ker H V (y a)) by exact_mod_cast fraction h v w vw (y a))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at e
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
