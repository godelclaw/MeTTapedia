import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines

/-!
# Erasing a crossing in the ordered Haar kernel

For a fixed direction, every transverse offset has one crossing
and two internal links. When the internal links are both free, one
may translate the two paths by the same element while leaving their
common crossing unchanged. The translation at the second endpoint
must be conjugated by the actual crossing.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedClassical
open SU2WilsonCoordinates

variable {n : ℕ}

def treeOffset (l : Link 4 (doubleIndex n)) :=
  ∀ i, l.2 < i → parity l.1 i = 0

def crossing (l : Link 4 (doubleIndex n)) := parity l.1 l.2 = 1

lemma tree_iff (l : Link 4 (doubleIndex n)) :
    IsTree l ↔ ¬ crossing l ∧ treeOffset l := by
  change _ ∧ treeOffset l ↔ ¬ parity l.1 l.2 = 1 ∧ treeOffset l
  have h := (parity l.1 l.2).isLt
  have : parity l.1 l.2 = 0 ↔ ¬ parity l.1 l.2 = 1 := by omega
  exact and_congr_left' this

lemma offset_step (l : Link 4 (doubleIndex n)) : treeOffset (next l) ↔ treeOffset l := by
  unfold treeOffset
  exact forall_congr' fun i => forall_congr' fun h =>
    by rw [show parity (next l).1 i = parity l.1 i from
        parity_add_step_of_ne l.1 l.2 i (ne_of_gt h)]

lemma crossing_step (l : Link 4 (doubleIndex n)) : crossing (next l) ↔ ¬ crossing l := by
  simp only [crossing,next,parity_add_step,SU2WilsonAveragedFourier.flip,Function.update_self]
  generalize parity l.1 l.2 = a
  fin_cases a <;> decide

lemma tail_next (l : Link 4 (doubleIndex n)) :
    tailState (next l) = if crossing l then next (tailState l) else tailState l :=
  by
    change headState l = _
    rw [headState_eq]
    unfold crossing
    split <;> simp_all

/-- Only internal links and crossings with a tree offset can change. -/
def moved (l : Link 4 (doubleIndex n)) := ¬ crossing l ∨ treeOffset l

lemma prev_fixed {l : Link 4 (doubleIndex n)} (h : ¬ crossing l)
    (ht : ¬ treeOffset l) : ¬ moved (prev l) := by
  have a := crossing_step (prev l)
  have b := offset_step (prev l)
  rw [next_prev] at a b
  simp [moved,← b,← a,ht,h]

def shift (e : Link 4 n) (g : SU2) (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) : SU2 :=
  if crossing l then
    if treeOffset l ∧ tailState l = e then g else 1
  else if treeOffset l then 1
  else if tailState l = e then g
  else if tailState l = next e then (U (prev l))⁻¹ * g * U (prev l) else 1

def shear (e : Link 4 n) (g : SU2) (U : Field (doubleIndex n)) :=
  shift e g U * U

@[fun_prop] lemma continuous_shear (e : Link 4 n) (g : SU2) : Continuous (shear e g) := by
  apply continuous_pi
  intro l
  have h : Continuous (fun U : Field (doubleIndex n) => shift e g U l) := by
    unfold shift
    split_ifs <;> first | exact continuous_const |
      exact (((continuous_apply (prev l)).inv).mul continuous_const).mul (continuous_apply (prev l))
  exact h.mul (continuous_apply l)

lemma shift_keep (e : Link 4 n) (g : SU2) (U X : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) :
    shift e g (U * keep moved X) l = shift e g U l := by
  by_cases h : crossing l
  · simp [shift,h]
  by_cases ht : treeOffset l
  · simp [shift,h,ht]
  simp [shift,h,ht,keep,prev_fixed h ht]

lemma integral_shear (e : Link 4 n) (g : SU2) (F : Field (doubleIndex n) → ℝ)
    (hf : Continuous F) : (∫ U, F (shear e g U)) = ∫ U, F U := by
  apply integral_refresh moved _ _ (hf.comp (continuous_shear e g)) hf
  intro U
  refine ⟨U⁻¹ * shift e g U * U, 1, fun X => congrArg F ?_⟩
  funext l
  simp only [shear,Pi.mul_apply,shift_keep,keep,Pi.inv_apply,Pi.one_apply]
  by_cases hl : moved l
  · simp only [hl,↓reduceIte]
    group
  · have hh : crossing l ∧ ¬treeOffset l := by simpa [moved] using hl
    simp [hl,shift,hh.1,hh.2]

lemma shear_rooted (e : Link 4 n) (g : SU2) (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) :
    rooted (shear e g U) l = shift e g U l * rooted U l := by
  by_cases h : IsTree l
  · obtain ⟨h₁,h₂⟩ := (tree_iff l).mp h
    simp [rooted_tree _ _ h,shift,h₁,h₂]
  · simp [rooted,keep,h,shear]

lemma pair_shear (e : Link 4 n) (g : SU2) (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) (ht : tailState l = e) :
    rooted (shear e g U) l * rooted (shear e g U) (next l) =
      g * (rooted U l * rooted U (next l)) := by
  rw [shear_rooted,shear_rooted]
  by_cases h : crossing l
  · by_cases ho : treeOffset l
    · simp [shift,offset_step,crossing_step,h,ho,ht,mul_assoc]
    have hn : rooted U l = U l := by simp [rooted,keep,tree_iff,h]
    simp only [shift,crossing_step,offset_step,h,ho,tail_next,ht,prev_next,hn,
      next_ne,not_true_eq_false, and_true,↓reduceIte]
    group
  · by_cases ho : treeOffset l
    · have hn := rooted_tree U l ((tree_iff l).mpr ⟨h,ho⟩)
      simp [shift,offset_step,crossing_step,h,ho,tail_next,ht,hn]
    simp [shift,offset_step,crossing_step,h,ho,ht,mul_assoc]

lemma fixed_shift {e : Link 4 n} (g : SU2) (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) (ht : tailState l ≠ e)
    (ht' : tailState l ≠ next e ∨ crossing l) :
    shift e g U l = 1 := by
  by_cases h : crossing l
  · simp [shift,h,ht]
  simp [shift,h,ht,ht'.resolve_right h]

lemma pair_fixed {e : Link 4 n} (g : SU2) (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n))
    (h₁ : tailState l ≠ e) (h₂ : tailState l ≠ next e) (h₃ : next (tailState l) ≠ e) :
    rooted (shear e g U) l * rooted (shear e g U) (next l) =
      rooted U l * rooted U (next l) := by
  have ht : tailState (next l) ≠ e := by
    rw [tail_next]; split <;> assumption
  have ht' : tailState (next l) ≠ next e ∨ crossing (next l) := by
    by_cases h : crossing l
    · left
      simp only [tail_next,h,↓reduceIte]
      intro he
      exact h₁ (by simpa using congrArg prev he)
    · exact .inr ((crossing_step _).mpr h)
  rw [shear_rooted,shear_rooted,fixed_shift g U l h₁ (.inl h₂),
    fixed_shift g U _ ht ht',one_mul,one_mul]

lemma mean_shear (e : Link 4 n) (g : SU2) (U : Field (doubleIndex n)) :
    mean (rooted (shear e g U)) e = frame g 1 (mean (rooted U) e) := by
  have h (ε : MaxwellAveragedBlock.Cell 4) :
      path (rooted (shear e g U)) e ε = g * path (rooted U) e ε * (1:SU2)⁻¹ := by
    rw [path_eq_gaugeFix_pair,gaugeFix_rooted,path_eq_gaugeFix_pair,gaugeFix_rooted,
      inv_one,mul_one]
    exact pair_shear e g U (MaxwellAveragedBlock.cellPoint e.1 ε,e.2)
      (by simp [tailState,lowerSite_cellPoint])
  simp only [mean,h,← frame_quaternion,map_smul,map_sum]

lemma mean_fixed {e d : Link 4 n} (g : SU2) (U : Field (doubleIndex n))
    (h₁ : d ≠ e) (h₂ : d ≠ next e) (h₃ : next d ≠ e) :
    mean (rooted (shear e g U)) d = mean (rooted U) d := by
  have h (ε : MaxwellAveragedBlock.Cell 4) :
      path (rooted (shear e g U)) d ε = path (rooted U) d ε := by
    rw [path_eq_gaugeFix_pair,gaugeFix_rooted,path_eq_gaugeFix_pair,gaugeFix_rooted]
    have ht : tailState (MaxwellAveragedBlock.cellPoint d.1 ε,d.2) = d := by
      simp [tailState,lowerSite_cellPoint]
    exact pair_fixed g U (MaxwellAveragedBlock.cellPoint d.1 ε,d.2)
      (by rw [ht]; exact h₁) (by rw [ht]; exact h₂) (by rw [ht]; exact h₃)
  simp only [mean,h]

variable {W : C(Field (doubleIndex n),ℝ)} {S : Finset (Link 4 n)}
  {s : Link 4 n → ℝ} {e : Link 4 n}

/-- Neither adjacent edge in the same coordinate line is tested.
Internal translations may depend on the common free crossing. -/
theorem remove_isolated (hw : Invariant W) (V : Field n) (he : e ∈ S)
    (hprev : prev e ∉ S) (hnext : next e ∉ S)
    (hf : ∀ g U, W (rooted (shear e g U)) = W (rooted U)) :
    observed s S W V = observed s (S.erase e) W V := by
  have hc (v : SU2) : observed s S W (Function.update V e v) = observed s S W V := by
    let g := v * (V e)⁻¹
    let F := fun U => W (rooted U) * ∏ l ∈ S,
      rho (s l) (mean (rooted U) l) (Function.update V e v l)
    have hF : Continuous F := by
      refine (W.continuous.comp continuous_rooted).mul (continuous_finsetProd _ fun l _ => ?_)
      have hm := (continuous_mean l).comp continuous_rooted
      have h := continuous_rho.comp (((continuous_const (y := s l)).prodMk hm).prodMk
        (continuous_const (y := Function.update V e v l)))
      exact h
    rw [observed_rooted hw,observed_rooted hw]
    change (∫ U, F U) = _
    rw [← integral_shear e g F hF]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [F]
    rw [hf]
    refine congrArg (W (rooted U) * ·) (prod_congr rfl fun l hl => ?_)
    by_cases h : l = e
    · subst l
      rw [mean_shear,Function.update_self]
      simpa [g,mul_assoc] using rho_frame (s e) g 1 (V e) (mean (rooted U) e)
    · have h₁ : l ≠ next e := fun h' => hnext (h' ▸ hl)
      have h₂ : next l ≠ e := fun h' => hprev (by rw [← h',prev_next]; exact hl)
      rw [Function.update_of_ne h,mean_fixed g U h h₁ h₂]
  rw [← observed_update e he V]
  simp_rw [hc]
  simp

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
