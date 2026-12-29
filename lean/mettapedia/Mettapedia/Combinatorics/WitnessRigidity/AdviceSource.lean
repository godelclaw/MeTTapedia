import Mettapedia.Combinatorics.WitnessRigidity.AdviceSharp
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationHosts

/-!
# A common hard input distribution for every sound program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead SkipLoad
open scoped Classical

noncomputable section

variable {I Q C : Type*} [Fintype I] [Fintype C]
variable {G : I → I → Prop} {side : I → Bool} {paint : I × I → C}
variable {M : Machine I Q} {x : Bits I} {k b n q c : ℕ}

/-- Condition the graph law on having enough live arcs. -/
def target (G : I → I → Prop) (x : Bits I) :=
  keep (source G) (Plenty G) x / bulk (source G) (Plenty G)

theorem target_support (h : ∀ i j, G i j → G j i) (hs : Across G side)
    (hx : target G x ≠ 0) : Legal G x ∧ Plenty G x := by
  have hh : keep (source G) (Plenty G) x ≠ 0 := by
    intro he
    exact hx (by simp [target,he])
  have hg := source_law h (fun i hi => hs i i hi rfl)
  exact ⟨(hg.support (kept hh).1).1,(kept hh).2⟩

theorem target_mass (G : I → I → Prop) (P : Bits I → Prop) :
    bulk (target G) P =
      bulk (source G) (fun x => Plenty G x ∧ P x) / bulk (source G) (Plenty G) := by
  rw [bulk,bulk,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : P x <;> simp [keep,target,hp,div_eq_mul_inv]

variable [Nonempty I]

omit [Fintype C] in
theorem target_law (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G) :
    Distribution (target G) := by
  have ht := plenty hg.toSparse hk hg.across hr Fintype.card_pos
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) ht
  have hh := source_law hg.sym (fun i hi => hg.across i i hi rfl)
  refine ⟨fun x => div_nonneg (keep_pos hh.pos _ _) hp.le,?_⟩
  unfold target
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self hp.ne'

variable [Fintype Q]

def bound (n b c q : ℕ) : ℝ :=
  200 * ((q : ℝ)^(b+1) * ((n : ℝ)+1)^fields b c *
    Real.exp (1 - (n : ℝ)/PercentRead.amplitude b c))

theorem conditional_bound (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    (hb : Fintype.card I < b*k) (hs : SoundRun G M) {P : Bits I → Prop}
    (hp : ∀ x, Legal G x → Plenty G x → P x →
      Replication.Within M x (Fintype.card I / 95)) :
    bulk (target G) P ≤ bound (Fintype.card I) b (Fintype.card C) (Fintype.card Q) := by
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
  have he := mass_bound (P := fun x => Plenty G x ∧ P x)
    hg (Replication.correct hs hb') (fun x hx hh => ⟨hh.1,(hp x hx hh.1 hh.2).fits hb G⟩)
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at he
  rw [target_mass,bound]
  have ht := plenty hg.toSparse hk hg.across hr Fintype.card_pos
  have hm := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) ht
  apply (div_le_iff₀ hm).mpr
  apply he.trans
  rw [mul_comm (200:ℝ),mul_assoc _ (200:ℝ)]
  exact le_mul_of_one_le_right (by positivity) (by linarith only [ht])

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
