import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFourier

/-!
# Directional Haar symmetries of the ordered block

In the coordinate tree gauge, each of the sixteen paths has only
two factors. The product Haar input then permits separate frames for
each coordinate line. Use these frames to remove observations from
open ends, without changing the concentration or the normalizer.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedGauge SU2WilsonAveragedFourier
open SU2WilsonAveragedClassical SU2WilsonCoordinates

variable {n : ℕ}

section Haar
variable {I : Type*}

def keep (p : I → Prop) (U : I → SU2) (l : I) := if p l then U l else 1

@[fun_prop] lemma continuous_keep (p : I → Prop) : Continuous (keep p) := by
  apply continuous_pi
  intro l
  by_cases h : p l <;> simp only [keep, h, ↓reduceIte] <;> fun_prop

variable [Fintype I]

lemma average_keep (p : I → Prop) (F : (I → SU2) → ℝ) (hc : Continuous F) :
    (∫ U, F U) = ∫ U, ∫ X, F (U * keep p X) := by
  have ha : Continuous (fun z : (I → SU2) × (I → SU2) => F (z.1 * keep p z.2)) :=
    hc.comp (continuous_fst.mul ((continuous_keep p).comp continuous_snd))
  have hi := ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := volume.prod volume)
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_right_eq_self F]
  simp

/-- Translate the refreshed coordinates on either side, with the
two translations allowed to depend on the frozen coordinates. -/
theorem integral_refresh (p : I → Prop) (F G : (I → SU2) → ℝ)
    (hf : Continuous F) (hg : Continuous G)
    (h : ∀ U, ∃ l r : I → SU2, ∀ X, F (U * keep p X) = G (U * keep p (l*X*r))) :
    (∫ U, F U) = ∫ U, G U := by
  rw [average_keep p F hf, average_keep p G hg]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  obtain ⟨l,r,h'⟩ := h U
  let f := fun X => G (U * keep p X)
  simp_rw [h']
  change (∫ X, f (l*X*r)) = ∫ X, f X
  rw [integral_mul_left_eq_self (fun X => f (X*r)), integral_mul_right_eq_self]

end Haar

def rooted (U : Field (doubleIndex n)) := keep (fun l => ¬ IsTree l) U

@[fun_prop] lemma continuous_rooted : Continuous (rooted (n := n)) := continuous_keep _

lemma rooted_tree (U : Field (doubleIndex n)) (l) (hl : IsTree l) : rooted U l = 1 :=
  by simp [rooted,keep,hl]

lemma gaugeFix_rooted (U : Field (doubleIndex n)) : gaugeFix (rooted U) = rooted U := by
  funext l
  simp [gaugeFix,WilsonDyadicGeometry.gaugeAct,coordinateGauge_eq_one _ (rooted_tree U)]

/-- Product Haar on the free links, realized by replacing the
tree entries of a full product by the identity. -/
theorem integral_rooted_eq (F : Field (doubleIndex n) → ℝ) (hf : Continuous F) :
    (∫ U, F (gaugeFix U)) = ∫ U, F (rooted U) := by
  let p := fun l : Link 4 (doubleIndex n) => ¬IsTree l
  apply integral_refresh p _ _ (hf.comp continuous_gaugeFix) (hf.comp continuous_rooted)
  intro U
  refine ⟨fun l => (U l)⁻¹ * coordinateGauge U l.1 * U l,
    fun l => (coordinateGauge U (l.1 + step l.2))⁻¹, fun X => congrArg F ?_⟩
  have hc : coordinateGauge (U * keep p X) = coordinateGauge U := by
    apply coordinateGauge_congr
    intro l hl
    simp [keep,p,hl]
  funext l
  by_cases h : IsTree l
  · rw [gaugeFix_tree _ _ h,rooted_tree _ _ h]
  · simp only [gaugeFix,WilsonDyadicGeometry.gaugeAct,hc,rooted,keep,Pi.mul_apply,p,
      h,not_false_eq_true,↓reduceIte]
    group

/-- The state after traversing an edge on its own coordinate line. -/
def next (e : Link 4 n) : Link 4 n := (e.1 + step e.2, e.2)

def prev (e : Link 4 n) : Link 4 n := (e.1 - step e.2, e.2)

@[simp] lemma prev_next (e : Link 4 n) : prev (next e) = e := by simp [prev,next]
@[simp] lemma next_prev (e : Link 4 n) : next (prev e) = e := by simp [prev,next]

@[simp] lemma next_ne (e : Link 4 n) : next e ≠ e := by
  intro h
  have he := congrArg (fun l : Link 4 n => l.1 e.2) h
  have : Fact (1 < n+3) := ⟨by omega⟩
  simp [next,step] at he

def tailState (l : Link 4 (doubleIndex n)) : Link 4 n := (lowerSite l.1,l.2)

def headState (l : Link 4 (doubleIndex n)) : Link 4 n := (lowerSite (l.1+step l.2),l.2)

lemma headState_eq (l : Link 4 (doubleIndex n)) :
    headState l = if parity l.1 l.2 = 1 then next (tailState l) else tailState l := by
  simp only [headState,lowerSite_add_step,next,tailState]
  split <;> simp

/-- Each direction has independent frames, indexed by site and direction. -/
def turn (h : Field n) (U : Field (doubleIndex n)) (l : Link 4 (doubleIndex n)) : SU2 :=
  h (tailState l) * U l * (h (headState l))⁻¹

lemma rooted_turn (h : Field n) (U : Field (doubleIndex n)) :
    rooted (turn h U) = turn h (rooted U) := by
  funext l
  by_cases ht : IsTree l
  · rw [rooted_tree _ _ ht,turn,rooted_tree _ _ ht,headState_eq]
    simp [ht.1]
  · simp [rooted,keep,ht,turn]

lemma path_turn (h : Field n) (U : Field (doubleIndex n)) (e : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    path (rooted (turn h U)) e ε =
      h e * path (rooted U) e ε * (h (next e))⁻¹ := by
  rw [path_eq_gaugeFix_pair, gaugeFix_rooted, path_eq_gaugeFix_pair, gaugeFix_rooted,
    rooted_turn]
  simp only [turn,tailState,headState,← MaxwellAveragedBlock.cellPoint_step,
    lowerSite_cellPoint,Prod.mk.eta,next]
  group

lemma mean_turn (h : Field n) (U : Field (doubleIndex n)) (e : Link 4 n) :
    mean (rooted (turn h U)) e = frame (h e) (h (next e)) (mean (rooted U) e) := by
  simp only [mean,path_turn,← frame_quaternion,map_smul,map_sum]

/-- Joint density of a selected set of retained links, with one
incoming weight or observable. All other retained links integrate out. -/
def observed (s : Link 4 n → ℝ) (S : Finset (Link 4 n))
    (W : C(Field (doubleIndex n),ℝ)) (V : Field n) : ℝ :=
  ∫ U, W U * ∏ e ∈ S, rho (s e) (mean U e) (V e)

def Invariant (W : C(Field (doubleIndex n),ℝ)) :=
  ∀ (g : Site 4 (doubleIndex n) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U) = W U

variable {W : C(Field (doubleIndex n),ℝ)} {S : Finset (Link 4 n)} {s : Link 4 n → ℝ}

lemma observed_rooted (hw : Invariant W) (s : Link 4 n → ℝ)
    (S : Finset (Link 4 n)) (V : Field n) :
    observed s S W V =
      ∫ U, W (rooted U) * ∏ e ∈ S, rho (s e) (mean (rooted U) e) (V e) := by
  let F : Field (doubleIndex n) → ℝ := fun U => W U * ∏ e ∈ S, rho (s e) (mean U e) (V e)
  have hc : Continuous F := by
    refine W.continuous.mul (continuous_finsetProd _ fun e _ => ?_)
    have hm := continuous_mean e
    have ht := continuous_rho.comp (((continuous_const (y := s e)).prodMk hm).prodMk
      (continuous_const (y := V e)))
    exact ht
  have he : ∀ U, F (gaugeFix U) = F U := by
    intro U
    simp only [F,mean_gaugeFix,show W (gaugeFix U) = W U from hw _ U]
  change (∫ U, F U) = ∫ U, F (rooted U)
  rw [← integral_rooted_eq F hc]
  simp_rw [he]

/-- Unobserved crossings may be kept fixed even when the frame
of an adjacent internal variable changes. -/
def needed (S : Finset (Link 4 n)) (l : Link 4 (doubleIndex n)) :=
  tailState l ∈ S ∨ parity l.1 l.2 ≠ 1

def restrictTurn (P : Link 4 (doubleIndex n) → Prop) (h : Field n)
    (U : Field (doubleIndex n)) (l : Link 4 (doubleIndex n)) :=
  if P l then turn h U l else U l

lemma integral_restrictTurn (P : Link 4 (doubleIndex n) → Prop) (h : Field n)
    (F : Field (doubleIndex n) → ℝ) :
    (∫ U, F (restrictTurn P h U)) = ∫ U, F U := by
  let a := keep P fun l => h (tailState l)
  let b := keep P fun l => (h (headState l))⁻¹
  have he (U) : restrictTurn P h U = a * U * b := by
    funext l
    by_cases hl : P l <;> simp [restrictTurn,hl,a,b,keep,turn]
  simp_rw [he]
  rw [integral_mul_left_eq_self (fun U => F (U*b)) a, integral_mul_right_eq_self]

lemma rooted_restrictTurn (P : Link 4 (doubleIndex n) → Prop) (h : Field n)
    (U : Field (doubleIndex n)) :
    rooted (restrictTurn P h U) = restrictTurn P h (rooted U) := by
  funext l
  have ht := congrFun (rooted_turn h U) l
  by_cases hl : P l
  · simpa only [rooted,keep,restrictTurn,hl,↓reduceIte] using ht
  · simp [rooted,keep,restrictTurn,hl]

lemma mean_restrictTurn (P : Link 4 (doubleIndex n) → Prop)
    (hp : ∀ l, needed S l → P l) (h : Field n) (U : Field (doubleIndex n))
    (e : Link 4 n) (he : e ∈ S) :
    mean (rooted (restrictTurn P h U)) e = frame (h e) (h (next e)) (mean (rooted U) e) := by
  rw [← mean_turn]
  have hh (ε : MaxwellAveragedBlock.Cell 4) :
      path (rooted (restrictTurn P h U)) e ε = path (rooted (turn h U)) e ε := by
    let l : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint e.1 ε,e.2)
    have ht : tailState l = e := by simp [l,tailState,lowerSite_cellPoint]
    have h₁ : P l := hp _ (.inl (ht.symm ▸ he))
    have h₂ : P (next l) := by
      apply hp
      by_cases h : parity l.1 l.2 = 1
      · right
        simp only [next,parity_add_step,SU2WilsonAveragedFourier.flip,Function.update_self,h]
        decide
      · left
        change headState l ∈ S
        simp only [headState_eq,h,↓reduceIte,ht,he]
    rw [path_eq_gaugeFix_pair,gaugeFix_rooted,path_eq_gaugeFix_pair,gaugeFix_rooted,
      rooted_restrictTurn,rooted_turn]
    change restrictTurn P h (rooted U) l * restrictTurn P h (rooted U) (next l) = _
    simp only [restrictTurn,h₁,h₂,↓reduceIte]
    rfl
  simp only [mean,hh]

set_option maxHeartbeats 600000 in
lemma observed_turn (hw : Invariant W) (P : Link 4 (doubleIndex n) → Prop)
    (hp : ∀ l, needed S l → P l) (h : Field n)
    (hf : ∀ U, W (restrictTurn P h (rooted U)) = W (rooted U))
    (V V' : Field n) (hv : ∀ e ∈ S, V' e = h e * V e * (h (next e))⁻¹) :
    observed s S W V' = observed s S W V := by
  rw [observed_rooted hw,observed_rooted hw]
  rw [← integral_restrictTurn P h (fun U => W (rooted U) * ∏ e ∈ S,
    rho (s e) (mean (rooted U) e) (V' e))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [show W (rooted (restrictTurn P h U)) = W (rooted U) by rw [rooted_restrictTurn,hf]]
  refine congrArg (W (rooted U) * ·) (prod_congr rfl fun e he => ?_)
  rw [hv e he, mean_restrictTurn P hp h U e he]
  exact rho_frame _ _ _ _ _

/-- Integrating one retained value deletes its normalized kernel. -/
lemma observed_update (e : Link 4 n) (he : e ∈ S) (V : Field n) :
    (∫ v : SU2, observed s S W (Function.update V e v)) =
      observed s (S.erase e) W V := by
  let G := fun U => W U * ∏ l ∈ S.erase e, rho (s l) (mean U l) (V l)
  have hc : Continuous G := by
    refine W.continuous.mul (continuous_finsetProd _ fun l _ => ?_)
    have hm := continuous_mean l
    have ht := continuous_rho.comp (((continuous_const (y := s l)).prodMk hm).prodMk
      (continuous_const (y := V l)))
    exact ht
  have h (v : SU2) : observed s S W (Function.update V e v) =
      ∫ U, G U * rho (s e) (mean U e) v := by
    unfold observed
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [G]
    rw [← prod_erase_mul _ _ he, Function.update_self, ← mul_assoc]
    refine congrArg (fun y : ℝ => W U * y * rho (s e) (mean U e) v) ?_
    apply prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  have hc' : Continuous (fun z : SU2 × Field (doubleIndex n) =>
      G z.2 * rho (s e) (mean z.2 e) z.1) := by
    have hm : Continuous (fun z : SU2 × Field (doubleIndex n) => mean z.2 e) :=
      (continuous_mean e).comp continuous_snd
    have ht := continuous_rho.comp (((continuous_const (y := s e)).prodMk hm).prodMk continuous_fst)
    exact (hc.comp continuous_snd).mul ht
  have hi := hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := volume.prod volume)
  simp_rw [h]
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul, integral_rho,mul_one]
  rfl

/-- At an open end only one line state changes. -/
lemma remove (hw : Invariant W) (V : Field n) {e a : Link 4 n} (he : e ∈ S)
    (ha : a = e ∨ a = next e)
    (hs : ∀ l ∈ S, l = a ∨ next l = a → l = e)
    (hf : ∀ (h : Field n), (∀ l, l ≠ a → h l = 1) →
      ∀ U, W (restrictTurn (needed S) h (rooted U)) = W (rooted U)) :
    observed s S W V = observed s (S.erase e) W V := by
  have hc (v : SU2) : observed s S W (Function.update V e v) = observed s S W V := by
    let h : Field n := fun i =>
      if i = a then (if a = e then v*(V e)⁻¹ else v⁻¹*V e) else 1
    have hh : ∀ i, i ≠ a → h i = 1 := fun i hi => by simp [h,hi]
    refine observed_turn hw (needed S) (fun _ => id) h (hf h hh) _ _ ?_
    intro l hl
    by_cases hle : l = e
    · subst l
      rcases ha with ha | ha <;> subst a <;> simp [h,next_ne,Ne.symm (next_ne e),mul_assoc]
    · have h₁ : l ≠ a := fun h => hle (hs l hl (.inl h))
      have h₂ : next l ≠ a := fun h => hle (hs l hl (.inr h))
      simp [Function.update_of_ne hle,hh _ h₁,hh _ h₂]
  rw [← observed_update e he V]
  simp_rw [hc]
  simp

/-- No coordinate line is observed around a whole period. -/
def OpenLines (S : Finset (Link 4 n)) := ∀ e : Link 4 n, ∃ k : ℕ, prev^[k] e ∉ S

theorem open_density (s : Link 4 n → ℝ) (V : Field n) (hS : OpenLines S) :
    observed s S 1 V = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨e,he⟩
    · simp [observed,h]
    have hb : ∃ a ∈ S, prev a ∉ S := by
      by_contra! h
      obtain ⟨k,hk⟩ := hS e
      apply hk
      clear hk
      induction k with
      | zero => exact he
      | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
    obtain ⟨a,ha,hprev⟩ := hb
    have hw : Invariant (1 : C(Field (doubleIndex n),ℝ)) := fun _ _ => rfl
    have hd : ∀ l ∈ S, l = a ∨ next l = a → l = a := by
      rintro l hl (h|h)
      · exact h
      · exact (hprev (by rw [← h,prev_next]; exact hl)).elim
    rw [remove hw V ha (.inl rfl) hd (fun _ _ _ => rfl)]
    apply ih _ (Finset.erase_ssubset ha)
    intro l
    obtain ⟨k,hk⟩ := hS l
    exact ⟨k,fun h => hk (mem_of_mem_erase h)⟩

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
