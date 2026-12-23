import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalEstimate

/-!
# Recovery at the threshold and monotonicity in the number of reads
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
open MaskPrice MaskPrice.TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p f : Word G → Bool} {ψ : Equiv.Perm G}
variable {a : NZ G} {j k n b : ℕ} {c : ℝ}

section
variable {I A : Type*}

theorem pad {k : ℕ} (t : QueryTree I Bool A k) (j : ℕ) (h : k ≤ j) :
    ∃ u : QueryTree I Bool A j, u.run = t.run := by
  induction t generalizing j with
  | done b => exact ⟨.done b,rfl⟩
  | @ask k i next ih =>
    cases j with
    | zero => omega
    | succ j =>
      choose u hu using fun v => ih v j (by omega)
      exact ⟨.ask i u,funext fun x => congrFun (hu (x i)) x⟩

end

theorem Estimable.mono (h : Estimable p a k c) (hk : k ≤ j) : Estimable p a j c := by
  choose e he using fun t : QueryTree (Site G) Bool ℤ k => pad t j hk
  obtain ⟨hc,est,hest⟩ := h
  let shrink := fun tab : ((Bool × ℕ → QueryTree (Site G) Bool ℤ j) → ℤ) =>
    fun t : Bool × ℕ → QueryTree (Site G) Bool ℤ k => tab (e ∘ t)
  have heq (R : Word G → Bool × ℕ) : shrink (table j R) = table k R := by
    funext t
    exact sum_congr rfl fun x _ => congrFun (he (t (R x))) x
  refine ⟨hc,est ∘ shrink,fun u b hb => ?_⟩
  simpa only [Function.comp_apply,heq] using hest u b hb

def best (a : NZ G) (f : Word G → Bool) : ℕ := univ.sup fun s => paid a (leave f s)

theorem best_eq (hb : FixedMaximum p ψ a b) : best a (test ψ p) = b := by
  obtain ⟨hu,s,hs⟩ := hb
  unfold best
  refine le_antisymm (Finset.sup_le fun z _ => hu z) (hs.symm.trans_le ?_)
  exact Finset.le_sup (f := fun z => paid a (leave (test ψ p) z)) (mem_univ s)

theorem exact_recovery (h : Binary G) (hp : Alternates p) (hk : 2*k + 2 = Fintype.card (Site G))
    (hpos : 0 < k) (hc : 1 ≤ c) : Estimable p a k c := by
  have : Nonempty (NZ G) := ⟨a⟩
  obtain ⟨read,hr⟩ := through_table hp (d := 2) (by decide) (by omega) hk (best a)
  refine ⟨zero_le_one.trans hc,fun t => (read t : ℝ),fun u b hb => ?_⟩
  have he := (hr _ (TwoHalves.extremal h hp u) (TwoHalves.faced h hp u)).trans (best_eq hb)
  have hh : (b : ℝ) ≤ c * b := le_mul_of_one_le_left (by positivity) hc
  simpa only [he] using And.intro hh hh

theorem one_le (h : Binary G) (hp : Alternates p) (hc : Estimable p a j c) : 1 ≤ c := by
  obtain ⟨hc,_,he⟩ := hc
  obtain ⟨b,hb⟩ := fixed_exists p (Equiv.refl G) a
  obtain ⟨h₁,h₂⟩ := he _ b hb
  have hh := h₁.trans (mul_le_mul_of_nonneg_left h₂ hc)
  have hp' : 0 < b := (Nat.mul_pos (by decide) positive).trans_le (range_bound h hp hb).1
  have hpos : (0 : ℝ) < b := by exact_mod_cast hp'
  have hu : (1 : ℝ) ≤ c^2 := le_of_mul_le_mul_right (by rw [one_mul,sq,mul_assoc]; exact hh) hpos
  nlinarith

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
