import Mettapedia.QuantumTheory.YangMills.RepairKernel

/-!
# Signed local frames for a punctured cube

Each selected site can have its own axes. Both endpoints of an altered
link are expressed in the same frame and a reflected link uses the
inverse at its other endpoint. The coordinate map works on rectangular
periods and does not require the frame to be an automorphism of the torus.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open V14HypercubicFDCensus (Hypercubic4)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

namespace LocalAxes

variable {n n' : Axis → ℕ} {m R : ℕ} {h p : Hypercubic4} {x : Site}
  {o y : Box n} {J : Box n ≃ Box n'}

def rotate (h : Hypercubic4) (x : Site) : Site := (move h (x,1)).1

theorem at_axis (h : Hypercubic4) (x : Site) (i : Axis) :
    rotate h x (h.perm i) = if h.reflected i then - x i else x i :=
  move_at h (x,1) i

theorem undo (h : Hypercubic4) (x : Site) : rotate h.inverse (rotate h x) = x :=
  congrArg Prod.fst (CenteredWords.undo h (x,1))

theorem compose (h p : Hypercubic4) (x : Site) :
    rotate h (rotate p x) = rotate (h.compose p) x := by
  funext j
  obtain ⟨i,rfl⟩ := (h.compose p).perm.surjective j
  rw [at_axis, Hypercubic4.compose_perm_apply, at_axis, at_axis, Hypercubic4.compose_reflected]
  cases p.reflected i <;> cases h.reflected (p.perm i) <;> simp

theorem in_block : rotate p x ∈ block m ↔ x ∈ block m := by
  simp only [mem_block]
  constructor
  · intro hx i
    specialize hx (p.perm i)
    rw [at_axis] at hx
    split at hx <;> simpa using hx
  · intro hx j
    obtain ⟨i,rfl⟩ := p.perm.surjective j
    rw [at_axis]
    split <;> simpa using hx i

def chart (p : Hypercubic4) (o : Box n) (x : Site) := shift o (rotate p x)

theorem respects (p : Hypercubic4) (o : Box n) :
    Respects p basis (unit n) (chart p o) := by
  rintro x ⟨i,b⟩
  funext j
  obtain ⟨l,rfl⟩ := p.perm.surjective j
  by_cases he : l = i
  · subst l
    cases b <;> cases hi : p.reflected i <;>
      simp [chart,shift,at_axis,delta,letter,unit,basis,hi] <;> abel
  · cases b <;> cases hl : p.reflected l <;> cases hi : p.reflected i <;>
      simp [chart,shift,at_axis,delta,letter,unit,basis,hi,hl,he]

theorem through (hj : Respects h (unit n) (unit n') J)
    (p : Hypercubic4) (o : Box n) (x : Site) :
    J (chart p o x) = chart (h.compose p) (J o) x := by
  have H := hj.length o (connector (rotate p x,1))
  have he {N : Axis → ℕ} (a : Box N) (v : Choice) :
      a + lengthVec (unit N) (connector v) = shift a v.1 := by
    funext j
    simp [shift,connector_vector,Finset.sum_apply,unit]
  rw [he,connector_map,he] at H
  unfold chart
  rw [← compose]
  exact H

theorem chart_mem (p : Hypercubic4) (o : Box n) (hx : x ∈ block m) :
    chart p o x ∈ box m o := box_eq.mpr ⟨_,in_block.mpr hx,rfl⟩

theorem chart_hit (p : Hypercubic4) (hy : y ∈ box m o) :
    ∃ x ∈ block m, chart p o x = y := by
  obtain ⟨z,hz,rfl⟩ := box_eq.mp hy
  refine ⟨rotate p.inverse z,in_block.mpr hz,?_⟩
  have he := compose p p.inverse z
  rw [Hypercubic4.compose_inverse] at he
  rw [chart,he]
  simp [rotate,move,Hypercubic4.one]

theorem chart_inj (hn : ∀ i, 2*m < n i) (p : Hypercubic4) (o : Box n) :
    Set.InjOn (chart p o) (block m) := by
  intro x hx y hy he
  have ha := shift_inj hn o (in_block.mpr hx) (in_block.mpr hy) he
  simpa only [undo] using congrArg (rotate p.inverse) ha

theorem box_map (hj : Respects h (unit n) (unit n') J) :
    J y ∈ box m (J o) ↔ y ∈ box m o := by
  constructor
  · intro hy
    obtain ⟨x,hx,he⟩ := chart_hit (h.compose Hypercubic4.one) hy
    rw [← through hj] at he
    exact J.injective he ▸ chart_mem _ o hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := chart_hit Hypercubic4.one hy
    rw [through hj]
    exact chart_mem _ _ hx

theorem compose_letter (h p : Hypercubic4) (a : Letter) :
    letter h (letter p a) = letter (h.compose p) a := by
  simp [letter]

theorem letter_onto (h : Hypercubic4) : Function.Surjective (letter h) := by
  intro a
  refine ⟨letter h.inverse a,?_⟩
  rw [compose_letter,Hypercubic4.compose_inverse]
  simp [letter]

theorem curve_pull {X : Type} [AddCommGroup X] {e : Axis → X} {g : X → Box n}
    (hg : Respects h e (unit n) g) (U : Field (Box n) SU2) (z : X) (a b : Letter) :
    curve e (pull h (unit n) g U) z a b =
    curve (unit n) U (g z) (letter h a) (letter h b) := by
  simp only [curve,face,hg.read_map,hg _ _]

theorem peak_pull (hj : Respects h (unit n) (unit n') J)
    (U : Field (Box n') SU2) (y : Box n) :
    peak (pull h (unit n') J U) y = peak U (J y) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,b⟩ _
    rw [curve_pull hj]
    exact curve_le_peak _ _ _ _
  · apply Finset.sup'_le
    rintro ⟨a,b⟩ _
    obtain ⟨a,rfl⟩ := letter_onto h a
    obtain ⟨b,rfl⟩ := letter_onto h b
    rw [← curve_pull hj]
    exact curve_le_peak _ _ _ _

def localField (p : Hypercubic4) (o : Box n) :=
    pull (E := SU2) p (unit n) (chart p o)

theorem local_pull (hj : Respects h (unit n) (unit n') J)
    (p : Hypercubic4) (o : Box n) (U : Field (Box n') SU2) :
    localField p o (pull h (unit n') J U) =
      localField (h.compose p) (J o) U := by
  funext l
  simp only [localField,pull,hj.read_map,compose_letter,through hj]

theorem local_gauge (p : Hypercubic4) (o : Box n) (U : Field (Box n) SU2) (g : Box n → SU2) :
    localField p o (CenteredWords.gauge (unit n) g U) =
    CenteredWords.gauge basis (g ∘ chart p o) (localField p o U) := by
  funext l
  have he := respects p o l.1 (l.2,false)
  change chart p o (l.1 + basis l.2) = _ at he
  simp only [CenteredWords.gauge,Function.comp_apply,localField,pull,read_gauge,he]

theorem local_continuous (p : Hypercubic4) (o : Box n) :
    Continuous (localField p o) := by
  apply continuous_pi
  intro l
  unfold localField pull CenteredWords.read
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

def locate (p : Hypercubic4) (m : ℕ) (o y : Box n) :=
  Classical.epsilon (fun z : Site => z ∈ block m ∧ chart p o z = y)

theorem location (p : Hypercubic4) (hy : y ∈ box m o) :
    locate p m o y ∈ block m ∧ chart p o (locate p m o y) = y :=
  Classical.epsilon_spec (chart_hit p hy)

theorem locate_map (hj : Respects h (unit n) (unit n') J)
    (p : Hypercubic4) (m : ℕ) (o y : Box n) :
    locate (h.compose p) m (J o) (J y) = locate p m o y := by
  simp only [locate,← through hj,Equiv.apply_eq_iff_eq]

def frame (p : Hypercubic4) (m R : ℕ) (o : Box n) (U : Field (Box n) SU2) (y : Box n) :=
  repairFrame (-(top m)) (top m) R (localField p o U) (locate p m o y)

theorem frame_pull (hj : Respects h (unit n) (unit n') J) (p : Hypercubic4)
    (m R : ℕ) (o : Box n) (U : Field (Box n') SU2) (y : Box n) :
    frame p m R o (pull h (unit n') J U) y = frame (h.compose p) m R (J o) U (J y) := by
  rw [frame,frame,local_pull hj,locate_map hj]

theorem frame_gauge (p : Hypercubic4) (hm : R < m) (U : Field (Box n) SU2) (g : Box n → SU2)
    (hy : y ∈ box m o) :
    frame p m R o (CenteredWords.gauge (unit n) g U) y =
      g (chart p o (top m)) * frame p m R o U y * (g y)⁻¹ := by
  simp only [frame,local_gauge,repairFrame_gauge (Patch.surrounds hm),
    Function.comp_apply,(location p hy).2]

theorem frame_continuous (p : Hypercubic4) (m R : ℕ) (o y : Box n) :
    Continuous (fun U : Field (Box n) SU2 => frame p m R o U y) := by
  refine Continuous.comp (g := fun W : Field Site SU2 =>
    repairFrame (-(top m)) (top m) R W (locate p m o y)) ?_ (local_continuous p o)
  unfold repairFrame
  split_ifs
  · have H := (continuous_apply (locate p m o y)).comp
      (tree_continuous (G := SU2) (outside (-(top m)) (top m) R) (top m))
    exact H
  · exact SU2CenteredBlock.continuous_run _ _ _

end LocalAxes

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
