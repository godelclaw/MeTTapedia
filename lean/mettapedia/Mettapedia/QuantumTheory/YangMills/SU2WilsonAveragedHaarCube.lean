import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarErasure

/-!
# A single fine cube is invisible to the open ordered block at Haar

The observation may be any collection of retained links omitting at
least one edge on each coordinate line. The inserted function
may use all edges of that fine cube at once. The proof removes open
ends, then free crossings, then leaves of the surviving forest.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock

variable {n : ℕ}

def cubeEdge (z : Site 4 (doubleIndex n)) (l : Link 4 (doubleIndex n)) :=
  l.1 l.2 = z l.2 ∧ ∀ i, l.1 i = z i ∨ l.1 i = z i + 1

def OnCube (z : Site 4 (doubleIndex n)) (W : C(Field (doubleIndex n),ℝ)) :=
  ∀ U V, (∀ l, cubeEdge z l → U l = V l) → W U = W V

def splitAt (z : Site 4 (doubleIndex n)) (i : Fin 4) := parity z i = 1

def central (z : Site 4 (doubleIndex n)) (e : Link 4 n) :=
  e.1 e.2 = lowerSite z e.2 ∧ splitAt z e.2

def visible (z : Site 4 (doubleIndex n)) (e : Link 4 n) :=
  ∃ l, cubeEdge z l ∧ treeOffset l ∧ tailState l = e

variable {z : Site 4 (doubleIndex n)} {l : Link 4 (doubleIndex n)}
  {e : Link 4 n} {S : Finset (Link 4 n)} {W : C(Field (doubleIndex n),ℝ)}
  {s : Link 4 n → ℝ}

lemma at_tail (h : cubeEdge z l) :
    (tailState l).1 (tailState l).2 = lowerSite z l.2 := by
  simp [tailState,lowerSite,h.1]

lemma at_split (h : cubeEdge z l) : crossing l ↔ splitAt z l.2 := by
  simp [crossing,splitAt,parity,h.1]

lemma at_upper (h : cubeEdge z l) (ht : treeOffset l) (i : Fin 4)
    (hi : l.2 < i) (hs : splitAt z i) :
    (tailState l).1 i = lowerSite z i + 1 := by
  rcases h.2 i with he|he
  · have hh : parity l.1 i = parity z i := by simp [parity,he]
    rw [ht i hi,show parity z i = 1 from hs] at hh
    contradiction
  · have hp : (z i).val % 2 = 1 := congrArg Fin.val hs
    simp [tailState,lowerSite,he,halfCoordinate_add_one,hp]

lemma upper_of_visible (h : visible z e) (i : Fin 4)
    (hi : e.2 < i) (hs : splitAt z i) : e.1 i = lowerSite z i + 1 := by
  obtain ⟨l,hl,ht,rfl⟩ := h
  exact at_upper hl ht i hi hs

lemma invariant_invisible (hW : OnCube z W) (hc : central z e) (he : ¬ visible z e)
    (g : SU2) (U : Field (doubleIndex n)) :
    W (rooted (shear e g U)) = W (rooted U) := by
  apply hW
  intro l hl
  rw [shear_rooted]
  have h : shift e g U l = 1 := by
    by_cases hdir : l.2 = e.2
    · have h₁ : crossing l := (at_split hl).mpr (hdir.symm ▸ hc.2)
      have h₂ : ¬ (treeOffset l ∧ tailState l = e) :=
        fun hp => he ⟨l,hl,hp.1,hp.2⟩
      simp [shift,h₁,h₂]
    · have h₁ : tailState l ≠ e := fun h => hdir (congrArg Prod.snd h)
      have h₂ : tailState l ≠ next e := fun h => hdir (congrArg Prod.snd h)
      exact fixed_shift g U l h₁ (.inl h₂)
  rw [h,one_mul]

/-- Among surviving edges one with greatest direction starts
at a leaf. Every smaller direction uses the upper slice. -/
lemma leaf (h : ∀ l ∈ S, central z l ∧ visible z l) (he : e ∈ S)
    (hm : ∀ l ∈ S, l.2 ≤ e.2) (l : Link 4 n) (hl : l ∈ S) :
    (l.1 = e.1 → l = e) ∧ (next l).1 ≠ e.1 := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  have heq := (h e he).1.1
  rcases (hm l hl).eq_or_lt with h'|h'
  · refine ⟨fun h₀ => Prod.ext h₀ h',?_⟩
    intro ha
    have hh := congrFun ha e.2
    have hbase := (h l hl).1.1
    rw [h'] at hbase
    simp [next,step,h',heq,hbase] at hh
  · have hhigh := upper_of_visible (h l hl).2 _ h' (h e he).1.2
    constructor <;> intro ha <;> have hh := congrFun ha e.2 <;>
      simp [next,step,h'.ne',hhigh,heq] at hh

lemma remove_leaf (hw : Invariant W) (V : Field n) (he : e ∈ S)
    (h : ∀ l ∈ S, (l.1 = e.1 → l = e) ∧ (next l).1 ≠ e.1) :
    observed s S W V = observed s (S.erase e) W V := by
  have hc (v : SU2) : observed s S W (Function.update V e v) = observed s S W V := by
    let g : Site 4 n → SU2 := fun x => if x = e.1 then v*(V e)⁻¹ else 1
    let k : Field n := fun i => g i.1
    have hk (U : Field (doubleIndex n)) :
        W (turn k (rooted U)) = W (rooted U) :=
      hw (fun x => g (lowerSite x)) (rooted U)
    have hr (U : Field (doubleIndex n)) :
        W (restrictTurn (fun _ => True) k (rooted U)) = W (rooted U) := by
      have heq : restrictTurn (fun _ => True) k (rooted U) = turn k (rooted U) := by
        funext d; simp [restrictTurn]
      rw [heq,hk]
    refine observed_turn hw (fun _ => True) (fun _ _ => trivial) k hr _ _ ?_
    intro l hl
    have h₁ := (h l hl).2
    by_cases hle : l = e
    · subst l
      simp [k,g,h₁,mul_assoc]
    · have h₂ := mt (h l hl).1 hle
      simp [Function.update_of_ne hle,k,g,h₁,h₂]
  rw [← observed_update e he V]
  simp_rw [hc]
  simp

def base (z : Site 4 (doubleIndex n)) (e : Link 4 n) : Link 4 n :=
  (Function.update e.1 e.2 (lowerSite z e.2),e.2)

lemma base_next (z : Site 4 (doubleIndex n)) (e : Link 4 n) :
    base z (next e) = base z e := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : i = e.2 <;> simp [base,next,step,h]

lemma base_prev (z : Site 4 (doubleIndex n)) (e : Link 4 n) :
    base z (prev e) = base z e := by
  rw [← base_next z (prev e),next_prev]

lemma base_eq (z : Site 4 (doubleIndex n)) (e : Link 4 n) :
    base z e = e ↔ e.1 e.2 = lowerSite z e.2 := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have := congrArg (fun l : Link 4 n => l.1 e.2) h
    simpa [base] using this.symm
  · simp [base,← h]

lemma base_member (hs : OpenLines S)
    (h : ∀ l ∈ S, prev l ∉ S → base z l = l) (he : e ∈ S) :
    base z e ∈ S ∧ prev (base z e) ∉ S := by
  obtain ⟨k,hk⟩ := hs e
  induction k generalizing e with
  | zero => exact (hk he).elim
  | succ k ih =>
    by_cases hp : prev e ∈ S
    · rw [Function.iterate_succ_apply] at hk
      rw [← base_prev z e]
      exact ih hp hk
    · rw [h _ he hp]
      exact ⟨he,hp⟩

lemma all_central (hs : OpenLines S)
    (h : ∀ l ∈ S, prev l ∉ S → base z l = l)
    (h' : ∀ l ∈ S, next l ∉ S → base z (next l) = next l ∨ central z l) :
    ∀ l ∈ S, central z l := by
  let T := S.filter fun l => ¬central z l
  have hm : Set.MapsTo next (T : Set (Link 4 n)) T := by
    intro l hl
    obtain ⟨ha,hb⟩ := mem_filter.mp hl
    have hu := base_member hs h ha
    have hn : base z (next l) ≠ next l := by
      rw [base_next]
      intro he
      apply hu.2
      rw [he,prev_next]
      exact ha
    apply mem_filter.mpr
    exact ⟨by
      by_contra ht
      exact hb ((h' _ ha ht).resolve_left hn),
      fun hc => hn ((base_eq _ _).mpr hc.1)⟩
  have hi : Function.Injective (next (n := n)) := fun a b ha => by
    simpa using congrArg prev ha
  have hp := Finset.surjOn_of_injOn_of_card_le next hm hi.injOn le_rfl
  intro l hl
  by_contra hbad
  obtain ⟨k,hk⟩ := hs l
  have hb : prev^[k] l ∈ T := by
    clear hk
    induction k with
    | zero => exact mem_filter.mpr ⟨hl,hbad⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a,ha,he⟩ := hp ih
      rw [← he,prev_next]
      exact ha
  exact hk (mem_filter.mp hb).1

lemma away (hW : OnCube z W) (a : Link 4 n)
    (ha : ∀ l, cubeEdge z l → needed S l → tailState l ≠ a ∧ headState l ≠ a)
    (h : Field n) (hh : ∀ l, l ≠ a → h l = 1) (U : Field (doubleIndex n)) :
    W (restrictTurn (needed S) h (rooted U)) = W (rooted U) := by
  apply hW
  intro l hl
  by_cases hn : needed S l
  · simp [restrictTurn,hn,turn,hh _ (ha l hl hn).1,hh _ (ha l hl hn).2]
  · simp [restrictTurn,hn]

lemma remove_start (hw : Invariant W) (hW : OnCube z W)
    (he : e ∈ S) (hp : prev e ∉ S) (ha : base z e ≠ e)
    (V : Field n) :
    observed s S W V = observed s (S.erase e) W V := by
  refine remove hw V he (.inl rfl) ?_ (away hW e ?_)
  · rintro l hl (h|h)
    · exact h
    · exact (hp (by rw [← h,prev_next]; exact hl)).elim
  · intro l hl hn
    have hb : tailState l ≠ e := by
      intro h
      rw [← h] at ha
      exact ha ((base_eq _ _).mpr (at_tail hl))
    refine ⟨hb,?_⟩
    change tailState (next l) ≠ e
    rw [tail_next]
    split
    · next h =>
      intro h'
      apply hp
      rw [← h',prev_next]
      exact hn.resolve_right (not_not.mpr h)
    · exact hb

lemma remove_end (hw : Invariant W) (hW : OnCube z W)
    (he : e ∈ S) (hp : next e ∉ S) (ha : base z (next e) ≠ next e)
    (hb : ¬central z e) (V : Field n) :
    observed s S W V = observed s (S.erase e) W V := by
  refine remove hw V he (.inr rfl) ?_ (away hW (next e) ?_)
  · rintro l hl (h|h)
    · exact (hp (h ▸ hl)).elim
    · simpa using congrArg prev h
  · intro l hl _
    have ht : tailState l ≠ next e := by
      intro h
      rw [← h] at ha
      exact ha ((base_eq _ _).mpr (at_tail hl))
    refine ⟨ht,?_⟩
    change tailState (next l) ≠ next e
    rw [tail_next]
    split
    · next h =>
      intro h'
      have h₁ : tailState l = e := by simpa using congrArg prev h'
      apply hb
      rw [← h₁]
      exact ⟨at_tail hl,(at_split hl).mp h⟩
    · exact ht

lemma central_isolated (h : ∀ l ∈ S, central z l) (he : e ∈ S) :
    prev e ∉ S ∧ next e ∉ S := by
  have hn : ∀ l ∈ S, next l ∉ S := by
    intro l hl hh
    have hu := (base_eq z _).mpr (h _ hh).1
    rw [base_next,(base_eq _ _).mpr (h _ hl).1] at hu
    exact next_ne l hu.symm
  exact ⟨fun hp => hn _ hp (by rwa [next_prev]),hn _ he⟩

/-- On any family missing an edge of each line, the observed
density with an arbitrary invariant cube insertion is constant,
exactly its Haar integral. The missing edges need not be aligned. -/
theorem cube_observed (hw : Invariant W) (hW : OnCube z W) (hs : OpenLines S)
    (s : Link 4 n → ℝ) (V : Field n) :
    observed s S W V = ∫ U, W U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [observed,h]
    have finish (e : Link 4 n) (he : e ∈ S)
        (hh : observed s S W V = observed s (S.erase e) W V) :
        observed s S W V = ∫ U, W U := by
      refine hh.trans (ih _ (erase_ssubset he) ?_)
      intro l
      obtain ⟨k,hk⟩ := hs l
      exact ⟨k,fun h => hk (mem_of_mem_erase h)⟩
    by_cases h₁ : ∀ e ∈ S, prev e ∉ S → base z e = e
    case neg =>
      push Not at h₁
      obtain ⟨e,he,hp,ha⟩ := h₁
      exact finish e he (remove_start hw hW he hp ha V)
    by_cases h₂ : ∀ e ∈ S, next e ∉ S → base z (next e) = next e ∨ central z e
    case neg =>
      push Not at h₂
      obtain ⟨e,he,hp,ha,hb⟩ := h₂
      exact finish e he (remove_end hw hW he hp ha hb V)
    have hc := all_central hs h₁ h₂
    by_cases hv : ∀ l ∈ S, visible z l
    · obtain ⟨e,he,hmax⟩ := S.exists_max_image Prod.snd h
      exact finish e he (remove_leaf hw V he
        (leaf (fun l hl => ⟨hc l hl,hv l hl⟩) he hmax))
    · push Not at hv
      obtain ⟨e,he,hin⟩ := hv
      obtain ⟨hp,hn⟩ := central_isolated hc he
      exact finish e he (remove_isolated hw V he hp hn
        (invariant_invisible hW (hc _ he) hin))

open SU2BoundaryResponse

theorem plaquette_onCube (p : Plaquette 4 (doubleIndex n)) :
    OnCube p.1 (plaquetteTrace p) := by
  intro U V h
  apply plaquetteTrace_local
  rintro l hl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  apply h
  have h₁ := p.2.2.ne
  have h₂ : ∀ μ i : Fin 4, (p.1 + step μ : Site 4 (doubleIndex n)) i = p.1 i ∨ (p.1 + step μ : Site 4 (doubleIndex n)) i = p.1 i + 1 := by
    intro μ i
    by_cases h : i = μ <;> simp [step,h]
  fin_cases i
  · exact ⟨rfl,fun _ => .inl rfl⟩
  · exact ⟨by simp [linkAt,step,h₁.symm],h₂ _⟩
  · exact ⟨by simp [linkAt,step,h₁],h₂ _⟩
  · exact ⟨rfl,fun _ => .inl rfl⟩

/-- Vanishing of the first Wilson insertion at Haar, without
a small-concentration assumption on any individual output kernel. -/
theorem plaquette_observed (p : Plaquette 4 (doubleIndex n)) (hs : OpenLines S)
    (s : Link 4 n → ℝ) (V : Field n) :
    observed s S (plaquetteTrace p) V = 0 := by
  rw [cube_observed (SU2WilsonAssembly.ScaleTwo.plaquetteTrace_gauge p)
    (plaquette_onCube p) hs,integral_plaquetteTrace_zero]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines
