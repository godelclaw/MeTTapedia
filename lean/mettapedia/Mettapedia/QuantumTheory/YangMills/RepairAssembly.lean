import Mettapedia.QuantumTheory.YangMills.RepairFrames

/-!
# Assembling local repairs with independent signed axes

An edge is replaced when it meets a selected hole. The test treats its
endpoints symmetrically. Separation is only needed on branches of positive
weight. In the chosen frame a whole lifted cube satisfies the same
curvature estimate as a single deterministic repair.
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

variable {n n' : Axis → ℕ} {m R : ℕ} {h : Hypercubic4} {x : Site}
  {o y : Box n} {J : Box n ≃ Box n'} {S : Finset (Box n)}

def touches (m R : ℕ) (o y z : Box n) :=
  y ∈ box m o ∧ z ∈ box m o ∧ (y ∈ box R o ∨ z ∈ box R o)

def owners (m R : ℕ) (S : Finset (Box n)) (y z : Box n) :=
  {o ∈ S | touches m R o y z}

def edge (m R : ℕ) (S : Finset (Box n)) (p : Box n → Hypercubic4) (U : Field (Box n) SU2)
    (y z : Box n) (v : SU2) : SU2 :=
  if e : (owners m R S y z).Nonempty then
    (frame (p e.choose) m R e.choose U y)⁻¹ * frame (p e.choose) m R e.choose U z
  else v

theorem reverse (m R : ℕ) (S : Finset (Box n)) (p : Box n → Hypercubic4)
    (U : Field (Box n) SU2) (y z : Box n) (v : SU2) :
    (edge m R S p U y z v)⁻¹ = edge m R S p U z y v⁻¹ := by
  have he : owners m R S z y = owners m R S y z := by
    ext a
    rw [owners,owners,Finset.mem_filter,Finset.mem_filter,touches,touches]
    exact and_congr_right fun _ => ⟨fun ⟨h,k,l⟩ => ⟨k,h,l.symm⟩,fun ⟨h,k,l⟩ => ⟨k,h,l.symm⟩⟩
  simp only [edge,he]
  split <;> simp

def assemble (m R : ℕ) (S : Finset (Box n)) (p : Box n → Hypercubic4)
    (U : Field (Box n) SU2) : Field (Box n) SU2 :=
  fun l => edge m R S p U l.1 (l.1 + unit n l.2) (U l)

theorem signed (m R : ℕ) (S : Finset (Box n)) (p : Box n → Hypercubic4)
    (U : Field (Box n) SU2) (y : Box n) (a : Letter) :
    CenteredWords.read (unit n) (assemble m R S p U) y a =
      edge m R S p U y (y + delta (unit n) a) (CenteredWords.read (unit n) U y a) := by
  rcases a with ⟨i,_|_⟩
  · rfl
  · simp [CenteredWords.read,assemble,reverse,delta,sub_eq_add_neg]

theorem assemble_gauge (hm : R < m) (S : Finset (Box n)) (p : Box n → Hypercubic4)
    (U : Field (Box n) SU2) (g : Box n → SU2) :
    assemble m R S p (CenteredWords.gauge (unit n) g U) =
      CenteredWords.gauge (unit n) g (assemble m R S p U) := by
  funext l
  simp only [assemble,CenteredWords.gauge,edge]
  split_ifs with e
  · obtain ⟨_,hx,hy,_⟩ := mem_filter.mp e.choose_spec
    rw [frame_gauge _ hm U g hx,frame_gauge _ hm U g hy]
    group
  · rfl

theorem assemble_continuous (m R : ℕ) (S : Finset (Box n)) (p : Box n → Hypercubic4) :
    Continuous (assemble m R S p) := by
  apply continuous_pi
  intro l
  simp only [assemble,edge]
  split_ifs
  · exact (frame_continuous _ _ _ _ _).inv.mul (frame_continuous _ _ _ _ _)
  · exact continuous_apply _

theorem assemble_empty (m R : ℕ) (p : Box n → Hypercubic4) (U : Field (Box n) SU2) :
    assemble m R ∅ p U = U := by
  funext l
  simp [assemble,edge,owners]

def DisjointCubes (m : ℕ) (S : Finset (Box n)) : Prop :=
  ∀ ⦃o⦄, o ∈ S → ∀ ⦃a⦄, a ∈ S → ∀ ⦃y⦄, y ∈ box m o → y ∈ box m a → o = a

theorem owner {z : Box n} (hs : DisjointCubes m S) (ho : o ∈ S) (hy : y ∈ box m o)
    (e : (owners m R S y z).Nonempty) : e.choose = o := by
  have he := mem_filter.mp e.choose_spec
  exact hs he.1 ho he.2.1 hy

theorem edge_inside (hs : DisjointCubes m S) (ho : o ∈ S) {z : Box n}
    (ht : touches m R o y z) (p : Box n → Hypercubic4) (U : Field (Box n) SU2) (v : SU2) :
    edge m R S p U y z v = (frame (p o) m R o U y)⁻¹ * frame (p o) m R o U z := by
  have e : (owners m R S y z).Nonempty := ⟨o,mem_filter.mpr ⟨ho,ht⟩⟩
  rw [edge,dite_eq_left e,owner hs ho ht.1 e]

theorem edge_outside (hs : DisjointCubes m S) (ho : o ∈ S) {z : Box n}
    (hy : y ∈ box m o) (ht : ¬ touches m R o y z)
    (p : Box n → Hypercubic4) (U : Field (Box n) SU2) (v : SU2) :
    edge m R S p U y z v = v := by
  rw [edge,dite_eq_right]
  intro e
  have he := mem_filter.mp e.choose_spec
  rw [owner hs ho hy e] at he
  exact ht he.2

theorem edge_pull {S' : Finset (Box n')} {p : Box n → Hypercubic4} {p' : Box n' → Hypercubic4}
    (hj : Respects h (unit n) (unit n') J)
    (hs : ∀ a, J a ∈ S' ↔ a ∈ S) (hp : ∀ a, p' (J a) = h.compose (p a))
    (hd : DisjointCubes m S') (R : ℕ) (U : Field (Box n') SU2) (y z : Box n) (v : SU2) :
    edge m R S p (pull h (unit n') J U) y z v = edge m R S' p' U (J y) (J z) v := by
  have he (a : Box n) : touches m R (J a) (J y) (J z) ↔ touches m R a y z := by
    simp only [touches,box_map hj]
  by_cases e : (owners m R S y z).Nonempty
  · obtain ⟨ha,ht⟩ := Finset.mem_filter.mp e.choose_spec
    rw [edge_inside hd ((hs _).mpr ha) ((he _).mpr ht),hp,edge,dite_eq_left e,
      frame_pull hj,frame_pull hj]
  · have hnot : ¬ (owners m R S' (J y) (J z)).Nonempty := by
      rintro ⟨a,ha⟩
      obtain ⟨a,rfl⟩ := J.surjective a
      obtain ⟨ha,ht⟩ := Finset.mem_filter.mp ha
      exact e ⟨a,Finset.mem_filter.mpr ⟨(hs a).mp ha,(he a).mp ht⟩⟩
    rw [edge,edge,dite_eq_right e,dite_eq_right hnot]

theorem assemble_pull {S' : Finset (Box n')} {p : Box n → Hypercubic4}
    {p' : Box n' → Hypercubic4} (hj : Respects h (unit n) (unit n') J)
    (hs : ∀ a, J a ∈ S' ↔ a ∈ S) (hp : ∀ a, p' (J a) = h.compose (p a))
    (hd : DisjointCubes m S') (R : ℕ) (U : Field (Box n') SU2) :
    assemble m R S p (pull h (unit n') J U) = pull h (unit n') J (assemble m R S' p' U) := by
  funext l
  have he := hj l.1 (l.2,false)
  change J (l.1 + unit n l.2) = _ at he
  rw [assemble,edge_pull hj hs hp hd,he,pull,pull,signed]

theorem on_edge (hs : DisjointCubes m S) (ho : o ∈ S)
    (hn : ∀ i, 2*m < n i) (hm : R < m) (p : Box n → Hypercubic4)
    (U : Field (Box n) SU2) (i : Axis) (hx : x ∈ block m) (hi : x + basis i ∈ block m) :
    localField (p o) o (assemble m R S p U) (x,i) =
      repair (-(top m)) (top m) R (localField (p o) o U) (x,i) := by
  let c := chart (p o) o
  have hout (a : Site) (ha : a ∈ block m) :
      a ∈ outside (-(top m)) (top m) R ↔ c a ∉ box R o := by
    constructor
    · rintro ⟨_,j,hj⟩ hmem
      obtain ⟨v,hv,he⟩ := chart_hit (p o) hmem
      have hh := chart_inj hn (p o) o (block_mono hm.le hv) ha he
      subst v
      have := abs_le.mp (mem_block.mp hv j)
      omega
    · intro he
      have hh : a ∉ block R := fun h => he (chart_mem (p o) o h)
      simp only [mem_block,not_forall,abs_le,not_and_or,not_le] at hh
      exact ⟨ha,by simpa only [or_comm] using hh⟩
  have href : touches m R o (c x) (c (x + basis i)) ↔
      replaceLink (-(top m)) (top m) R x i := by
    have hc := chart_mem (p o) o hx
    have hc' := chart_mem (p o) o hi
    change c x ∈ _ at hc
    change c (x+basis i) ∈ _ at hc'
    rw [touches,replaceLink,hout _ hx,hout _ hi]
    change _ ↔ x ∈ block m ∧ x + basis i ∈ block m ∧ _
    simp only [hc,hc',hx,hi,true_and,not_and_or,not_not]
  have hl (a : Site) (ha : a ∈ block m) : locate (p o) m o (c a) = a :=
    chart_inj hn (p o) o (location (p o) (chart_mem (p o) o ha)).1 ha
      (location (p o) (chart_mem (p o) o ha)).2
  have he := respects (p o) o x (i,false)
  change c (x + basis i) = c x + _ at he
  change CenteredWords.read (unit n) (assemble m R S p U) (c x) (letter (p o) (i,false)) = _
  rw [signed,← he]
  by_cases h : touches m R o (c x) (c (x+basis i))
  · rw [edge_inside hs ho h,repair,ite_eq_left (href.mp h),frame,frame,hl _ hx,hl _ hi]
  · rw [edge_outside hs ho (chart_mem _ _ hx) h,repair_eq _ (mt href.mpr h)]
    rfl

theorem signed_alignment {F : Field Site SU2} {q : Site → SU2} {δ : ℝ}
    (ha : Aligned gap F (block m) q δ) (a : Letter)
    (hx : x ∈ block m) (hy : x + delta basis a ∈ block m) :
    gap (q x * CenteredWords.read basis F x a) (q (x + delta basis a)) ≤ δ := by
  rcases a with ⟨i,_|_⟩
  · exact ha x i hx hy
  · simp only [CenteredWords.read,delta,ite_true,← sub_eq_add_neg] at hy ⊢
    rw [← chord.right _ _ (F (x-basis i,i)),inv_mul_cancel_right,chord.symm]
    simpa only [sub_add_cancel] using ha (x-basis i) i hy (by simpa)

theorem rotate_step (p : Hypercubic4) (x : Site) (i : Axis) :
    rotate p (x + basis i) = rotate p x + delta basis (letter p (i,false)) := by
  funext j
  obtain ⟨l,rfl⟩ := p.perm.surjective j
  by_cases he : l = i
  · subst l
    cases hi : p.reflected i <;> simp [at_axis,delta,letter,basis,hi]
    abel
  · cases hl : p.reflected l <;> cases hi : p.reflected i <;>
      simp [at_axis,delta,letter,basis,hi,hl,he]

theorem unrotate (p : Hypercubic4) (o : Box n) (x : Site) :
    chart p o (rotate p.inverse x) = shift o x := by
  rw [chart,compose,Hypercubic4.compose_inverse]
  simp [rotate,move,Hypercubic4.one]

theorem original_axes {p : Hypercubic4} {U : Field (Box n) SU2} {q : Site → SU2} {δ : ℝ}
    (ha : Aligned gap (localField p o U) (block m) q δ) :
    Aligned gap (readBox o U) (block m) (q ∘ rotate p.inverse) δ := by
  intro z i hz hi
  have he := (in_block (p := p.inverse)).mpr hi
  rw [rotate_step] at he
  have ht := signed_alignment ha _ (in_block.mpr hz) he
  rw [localField,(respects p o).read_map,compose_letter,Hypercubic4.compose_inverse,unrotate] at ht
  simp only [Function.comp_apply,rotate_step]
  simpa [letter,CenteredWords.read,readBox] using ht

end LocalAxes

namespace Test

open LocalAxes

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {m R : ℕ} {o : Box n}
  {A : Box n → Bool} {U : Field (Box n) SU2} {T : Test} {rank : Box n ↪ ℕ}

theorem cubes (hp : T.prob U A ≠ 0) (hw : 2*m ≤ T.outer) :
    DisjointCubes m (T.chosen rank A) := by
  intro x hx y hy z hzx hzy
  have he := CoverBox.add hzx (CoverBox.symm hzy)
  rw [← two_mul] at he
  exact separated hp hx hy (CoverBox.mono hw _ he)

theorem quiet_frame (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hr : T.inner ≤ R) (hm : R < m) (hw : m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (p : Hypercubic4) :
    Control gap (localField p o U) (outside (-(top m)) (top m) R) T.ε := by
  intro x i j hx _ _ _
  have hs : chart p o x ∈ T.shell o := by
    refine mem_sdiff.mpr ⟨CoverBox.mono hw _ (chart_mem p o hx.1),?_⟩
    intro he
    obtain ⟨z,hz,hzy⟩ := chart_hit p (CoverBox.mono hr _ he)
    have hh := chart_inj hn p o (block_mono hm.le hz) hx.1 hzy
    subst z
    obtain ⟨a,ha⟩ := hx.2
    have := abs_le.mp (mem_block.mp hz a)
    omega
  have he := (curve_le_peak U (chart p o x) (letter p (i,false)) (letter p (j,false))).trans
    ((checked hp (mem_chosen.mp ho).1).2 _ hs).le
  rw [← curve_pull (respects p o),← unit_rect] at he
  simpa [rect,run,CenteredWords.read,delta,lengthVec,localField] using he

theorem assembled_control (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (p : Box n → Hypercubic4) :
    Control gap (readBox o (assemble m R (T.chosen rank A) p U))
      (block m) (4 * (treeCost m * T.ε)) := by
  have ha := repair_aligned chord T.pos.le (Patch.surrounds hm) (width m)
    (quiet_frame hp ho hr hm (by omega) hn (p o))
  refine Aligned.squares (original_axes (p := p o) (q :=
    repairFrame (-(top m)) (top m) R (localField (p o) o U)) ?_) chord
  intro x i hx hi
  rw [on_edge (cubes hp hw) ho hn hm p U i hx hi]
  exact ha x i hx hi

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
