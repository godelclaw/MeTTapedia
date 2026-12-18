import Mettapedia.Algebra.LaurentPair

/-!
# Laurent tensors on the plane of zero total momentum

Use I independent arguments and one additional argument labelled none.
Each exponent records a displacement from the last argument. Multiplication
by a variable in the last argument shifts every independent displacement by
minus one in the chosen direction. Projection of an independent argument
to momentum zero simply drops its displacement. These rules also apply
to subsets of the arguments during exterior division.

This develops the finite Laurent algebra of *Continuum Yang–Mills Theory*,
§8.5.1, including the degree shift in (8.25). The proofs use a split
direction in the original exponent group, with projection onto the
remaining variables during induction. The dimension is a parameter.
The weighted estimates on infinite series are separate analytic questions.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.Algebra.Laurent.Momentum
open Form

abbrev Sites (I D : Type*) := I → D → ℤ
abbrev Tensor (I D : Type*) := Form (Option I) D (Sites I D)

variable {I D : Type*} [DecidableEq I] [LinearOrder D]

def coordinate (i : I) (d : D) : Sites I D →+ ℤ where
  toFun x := x i d
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A positive shift of one independent argument. -/
def single (i : I) (d : D) : Sites I D :=
  fun k e => if i = k ∧ d = e then 1 else 0

/-- The compensating shift of the dependent argument. -/
def joint (S : Finset I) (d : D) : Sites I D :=
  fun k e => if k ∈ S ∧ d = e then -1 else 0

def separate (i : I) : Frame D (Sites I D) where
  axis d := ⟨single i d, coordinate i d, by change single i d i d = 1; simp [single]⟩
  orthogonal d e h := by change single i e i d = 0; simp [single, h.symm]

def together (S : Finset I) (i : I) (hi : i ∈ S) : Frame D (Sites I D) where
  axis d := ⟨joint S d, -coordinate i d, by change -joint S d i d = 1; simp [joint, hi]⟩
  orthogonal d e h := by change -joint S e i d = 0; simp [joint, h.symm]

def forget (i : I) (x : Sites I D) : Sites I D := fun j d => if i = j then 0 else x j d

omit [LinearOrder D] in
@[simp] theorem forget_twice (i : I) (x : Sites I D) : forget i (forget i x) = forget i x := by
  funext k d
  by_cases h : i = k <;> simp [forget, h]

theorem forget_separate {i k : I} (h : i ≠ k) (d : D) (x : Sites I D) :
    forget i (x + single k d) = forget i x + single k d := by
  funext j e
  by_cases hh : i = j
  · subst j; simp [forget, single, h.symm]
  · simp [forget, hh]

theorem forget_joint (i : I) (S : Finset I) (d : D) (x : Sites I D) :
    forget i (x + joint S d) = forget i x + joint (S.erase i) d := by
  funext j e
  by_cases hh : i = j
  · subst j; simp [forget, joint]
  · simp [forget, joint, hh, Ne.symm hh]

theorem separate_resetList (i : I) (l : List D) (x : Sites I D) (j : I) (e : D) :
    ((separate i).resetList l x) j e = if i = j ∧ e ∈ l then 0 else x j e := by
  induction l generalizing x with
  | nil => simp [Frame.resetList]
  | cons d l ih =>
    rw [Frame.resetList, Function.comp_apply, ih]
    change (if i = j ∧ e ∈ l then 0 else (x - x i d • single i d) j e) = _
    by_cases h : i = j
    · subst j
      by_cases he : d = e
      · subst e; simp only [Pi.sub_apply, Pi.smul_apply]; simp [single]
      · simp [single, he, Ne.symm he]
    · simp [single, h]

variable [Fintype D]

theorem separate_reset (i : I) : (separate i).reset = forget (D := D) i := by
  funext x j e
  simp [Frame.reset, separate_resetList, forget]

/-- At one independent momentum the projection sends every exponent to zero. -/
theorem one_reset [Subsingleton I] (i : I) (x : Sites I D) : (separate i).reset x = 0 := by
  rw [separate_reset]
  funext j e
  simp [forget, Subsingleton.elim i j]

/-- The two basic differentials. -/
def ind (i : I) : Module.End ℝ (Tensor I D) := boundary (some i) (single i)
def dep (S : Finset I) : Module.End ℝ (Tensor I D) := boundary none (joint S)

def primitive (i : I) : Module.End ℝ (Tensor I D) := fill (some i) (separate i)
def projectOut (i : I) : Module.End ℝ (Tensor I D) := push (forget i)

omit [Fintype D] [LinearOrder D] in
@[simp] theorem project_twice (i : I) (x : Tensor I D) :
    projectOut i (projectOut i x) = projectOut i x := by
  have he : extend (mono ∘ forget i) * extend (mono ∘ forget i) =
      extend (mono ∘ forget (D := D) i) := by
    apply ext_mono
    intro x
    simp [Module.End.mul_apply]
  funext c
  exact LinearMap.congr_fun he (x c)

theorem project_dep (i : I) (S : Finset I) (x : Tensor I D) :
    projectOut i (dep S x) = dep (S.erase i) (projectOut i x) := by
  unfold projectOut dep
  rw [← Module.End.mul_apply, push_boundary none (forget_joint i S), Module.End.mul_apply]

theorem project_ind {i j : I} (h : i ≠ j) (x : Tensor I D) :
    projectOut i (ind j x) = ind j (projectOut i x) := by
  unfold projectOut ind
  rw [← Module.End.mul_apply, push_boundary (some j) (forget_separate h), Module.End.mul_apply]

@[simp] theorem project_ind_self (i : I) (x : Tensor I D) : projectOut i (ind i x) = 0 := by
  have he : ∀ d : D, ∀ v, forget i (v + single i d) = forget i v + 0 := by
    intro d v
    funext j e
    by_cases h : i = j <;> simp [forget, single, h]
  unfold projectOut ind
  rw [← Module.End.mul_apply, push_boundary (some i) he, Module.End.mul_apply]
  have hδ : diff (0 : Sites I D) = 0 := by apply ext_mono; intro v; simp
  have hb : (boundary (some i) (fun _ : D => (0 : Sites I D))) = 0 := by
    unfold boundary
    apply sum_eq_zero
    intro d _
    apply LinearMap.ext
    intro u
    funext c
    simp [lower_apply, hδ]
  rw [hb]
  rfl

theorem ind_primitive {i j : I} (h : i ≠ j) (x : Tensor I D) :
    ind i (primitive j x) = primitive j (ind i x) := by
  apply swap_fill (Option.some_injective I |>.ne h)
  intro d e
  change single i e j d = 0
  simp [single, h]

theorem ind_primitive_self (i : I) {p : ℕ} {x : Tensor I D}
    (hx : Degree (some i) p x) (hp : 0 < p) (hc : ind i x = 0) : ind i (primitive i x) = x :=
  hx.solve (separate i) hp hc

theorem ind_primitive_scalar (i : I) {x : Tensor I D}
    (hx : Degree (some i) 0 x) : ind i (primitive i x) = x - projectOut i x := by
  have he := boundary_fill_scalar (separate i) hx
  rw [separate_reset] at he
  exact he

theorem ind_dep (i : I) (S : Finset I) (x : Tensor I D) :
    ind i (dep S x) = dep S (ind i x) := swap_boundary (by simp) _ _ _

theorem ind_ind {i j : I} (h : i ≠ j) (x : Tensor I D) :
    ind i (ind j x) = ind j (ind i x) := swap_boundary (by simpa) _ _ _

theorem ind_fill_dep {i j : I} (h : i ≠ j) (S : Finset I) (hj : j ∈ S) (x : Tensor I D) :
    ind i (fill none (together S j hj) x) = fill none (together S j hj) (ind i x) := by
  apply swap_fill (by simp)
  intro d e
  change -single i e j d = 0
  simp [single, h]

/-- A form of degree p in the dependent argument. Each active independent
argument is a closed one-form, and the inactive arguments are scalars. -/
structure Transverse (S : Finset I) (p : ℕ) (x : Tensor I D) : Prop where
  last : Degree none p x
  grade : ∀ i, Degree (some i) (if i ∈ S then 1 else 0) x
  closed : ∀ i ∈ S, ind i x = 0

variable {i : I} {S : Finset I} {p : ℕ} {x : Tensor I D}

theorem Transverse.sub {y : Tensor I D} (hx : Transverse S p x) (hy : Transverse S p y) :
    Transverse S p (x - y) where
  last := hx.last.sub hy.last
  grade j := (hx.grade j).sub (hy.grade j)
  closed j h := by rw [map_sub, hx.closed j h, hy.closed j h, sub_zero]

theorem Transverse.dep (hx : Transverse S p x) (R : Finset I) :
    Transverse S (p-1) (dep R x) where
  last := degree_boundary hx.last _
  grade j := degree_boundary_other (by simp) (hx.grade j) _
  closed j h := by rw [ind_dep, hx.closed j h, map_zero]

theorem Transverse.project (hx : Transverse S p x) (hi : i ∉ S) :
    Transverse S p (projectOut i x) where
  last := hx.last.push _
  grade j := (hx.grade j).push _
  closed j h := by rw [← project_ind (ne_of_mem_of_not_mem h hi).symm, hx.closed j h, map_zero]

theorem Transverse.fill_last (hx : Transverse S p x) (hi : i ∉ S) (R : Finset I) (hi' : i ∈ R) :
    Transverse S (p+1) (fill none (together R i hi') x) where
  last := degree_fill hx.last _ _
  grade j := degree_fill_other (by simp) (hx.grade j) _ _
  closed j h := by
    rw [ind_fill_dep (ne_of_mem_of_not_mem h hi), hx.closed j h, map_zero]

/-- Dropping an argument after the first primitive preserves closure
in every other independent argument. -/
theorem Transverse.drop (hx : Transverse (insert i S) p x) (hi : i ∉ S) :
    Transverse S (p+1) (ind i (fill none (together (insert i S) i (mem_insert_self _ _)) x)) where
  last := degree_boundary_other (by simp) (degree_fill hx.last _ _) _
  grade j := by
    by_cases h : j = i
    · subst j
      have hh := hx.grade i
      simp only [mem_insert_self, ite_true] at hh
      rw [ite_eq_right hi]
      exact degree_boundary (degree_fill_other (by simp) hh _ _) _
    · have hh := hx.grade j
      simp only [mem_insert, h, false_or] at hh
      exact degree_boundary_other (by simp [h]) (degree_fill_other (by simp) hh _ _) _
  closed j h := by
    have hji := ne_of_mem_of_not_mem h hi
    rw [ind_ind hji, ind_fill_dep hji, hx.closed j (mem_insert_of_mem h), map_zero, map_zero]

/-- Lift an argument currently of degree zero. Its own closure
is checked separately after correction. -/
theorem Transverse.restore (hx : Transverse S p x) (hi : i ∉ S) :
    Degree none p (primitive i x) ∧
    (∀ j, Degree (some j) (if j ∈ insert i S then 1 else 0) (primitive i x)) ∧
    (∀ j ∈ S, ind j (primitive i x) = 0) := by
  refine ⟨degree_fill_other (by simp) hx.last _ _, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      have hh := hx.grade i
      rw [ite_eq_right hi] at hh
      rw [ite_eq_left (mem_insert_self _ _)]
      exact degree_fill hh _ _
    · simp only [mem_insert, h, false_or]
      exact degree_fill_other (by simp [h]) (hx.grade j) _ _
  · intro j h
    rw [ind_primitive (ne_of_mem_of_not_mem h hi), hx.closed j h, map_zero]

/-- Lift the dependent momentum while preserving all independent
transversality conditions. Each step removes one argument and increases
the dependent exterior degree by two. Above the spatial dimension the
terminal form vanishes. -/
theorem lift_dependent (hx : Transverse S p x) (hc : dep S x = 0)
    (hp : 0 < p) (hd : Fintype.card D < p + 2 * S.card) :
    ∃ y, Transverse S (p+1) y ∧ dep S y = x := by
  induction S using Finset.induction_on generalizing p x with
  | empty =>
    simp only [card_empty, mul_zero, add_zero] at hd
    refine ⟨0, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => map_zero _⟩, ?_⟩
    rw [map_zero, hx.last.top hd]
  | @insert i S hi ih =>
    let R := insert i S
    let a : Frame D (Sites I D) := together R i (mem_insert_self _ _)
    let z := defect none (some i) a (single i) x
    have hz : Transverse S (p+2) z :=
      (hx.drop hi).fill_last hi R (mem_insert_self _ _)
    have hzx : dep R z = ind i (fill none a x) :=
      boundary_defect (by simp) a (single i) hx.last hp hc (hx.closed i (mem_insert_self _ _))
    have hr : R.erase i = S := erase_insert hi
    have hpc : dep S (projectOut i z) = 0 := by
      have hh := project_dep i R z
      rw [hr] at hh
      rw [← hh, hzx]
      exact project_ind_self i _
    rw [card_insert_of_notMem hi] at hd
    obtain ⟨u,hu,hu'⟩ := ih (hz.project hi) hpc (by omega) (by omega)
    have hw : Transverse S (p+2) (z - dep R u) := hz.sub (hu.dep R)
    have hwi := hw.grade i
    rw [ite_eq_right hi] at hwi
    let w := primitive i (z - dep R u)
    have hzw : ind i w = z - dep R u := by
      have hu₀ := project_dep i S u
      rw [erase_eq_of_notMem hi, hu', project_twice] at hu₀
      unfold w
      rw [ind_primitive_scalar i hwi, map_sub, project_dep i R, hr, ← hu₀, sub_self, sub_zero]
    have hcz : dep R (ind i w) = dep R z := by
      rw [hzw, map_sub]
      have h₀ : dep R (dep R u) = 0 := boundary_twice _ _ _
      rw [h₀, sub_zero]
    have hcorr := correct (show (none : Option I) ≠ some i by simp) a (single i)
      hx.last hp hc (hx.closed i (mem_insert_self _ _)) (z := w) hcz
    have hw' := hw.restore hi
    refine ⟨fill none a x - dep R w, ⟨?_, ?_, ?_⟩, hcorr.1⟩
    · exact (degree_fill hx.last a _).sub (degree_boundary hw'.1 _)
    · intro j
      exact (degree_fill_other (by simp) (hx.grade j) a _).sub
        (degree_boundary_other (by simp) (hw'.2.1 j) _)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hcorr.2
      · have hk := ne_of_mem_of_not_mem hj hi
        have he : ind j (fill none a x) = 0 := by
          unfold a
          rw [ind_fill_dep hk, hx.closed j (mem_insert_of_mem hj), map_zero]
        have he' : ind j w = 0 := hw'.2.2 j hj
        rw [map_sub, he, ind_dep, he', map_zero, sub_zero]


/-- Product of differences in the independent arguments. -/
def contract : List I → Module.End ℝ (Tensor I D)
  | [] => 1
  | i :: l => contract l * ind i

/-- Primitives in the opposite order. -/
def liftList : List I → Module.End ℝ (Tensor I D)
  | [] => 1
  | i :: l => primitive i * liftList l

theorem contract_comm (i : I) (l : List I) (x : Tensor I D) :
    ind i (contract l x) = contract l (ind i x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [contract, Module.End.mul_apply, Module.End.mul_apply, ih]
    by_cases h : i = j
    · subst j; rfl
    · rw [ind_ind h]

theorem contract_dep (S : Finset I) (l : List I) (x : Tensor I D) :
    dep S (contract l x) = contract l (dep S x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [contract, Module.End.mul_apply, Module.End.mul_apply, ih, ind_dep]

theorem contract_closed {l : List I} (hi : i ∈ l) (x : Tensor I D) :
    ind i (contract l x) = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    rw [contract, Module.End.mul_apply]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [contract_comm, show ∀ y : Tensor I D, ind _ (ind _ y) = 0 from
        fun y => boundary_twice _ _ y, map_zero]
    · exact ih hi _

theorem contract_primitive {l : List I} (hi : i ∉ l) (x : Tensor I D) :
    contract l (primitive i x) = primitive i (contract l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [contract, Module.End.mul_apply, Module.End.mul_apply, ind_primitive (Ne.symm hi.1), ih hi.2]

theorem ind_liftList {l : List I} (hi : i ∉ l) (x : Tensor I D) :
    ind i (liftList l x) = liftList l (ind i x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [liftList, Module.End.mul_apply, Module.End.mul_apply, ind_primitive hi.1, ih hi.2]

theorem degree_liftList_other (l : List I) {j : Option I} (h : ∀ k ∈ l, j ≠ some k)
    (hx : Degree j p x) : Degree j p (liftList l x) := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    exact degree_fill_other (h i (by simp)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
      (separate i) _

theorem degree_contract_other (l : List I) {j : Option I} (h : ∀ k ∈ l, j ≠ some k)
    (hx : Degree j p x) : Degree j p (contract l x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih =>
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      (degree_boundary_other (h i (by simp)) hx (single i))

theorem degree_liftList {l : List I} (hl : l.Nodup) (hi : i ∈ l) (hx : Degree (some i) p x) :
    Degree (some i) (p+1) (liftList l x) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with h | hi
    · subst j
      exact degree_fill (degree_liftList_other l
        (fun k hk => by simp [(ne_of_mem_of_not_mem hk hj).symm]) hx) (separate i) _
    · exact degree_fill_other (by simp [ne_of_mem_of_not_mem hi hj])
        (ih hl hi) (separate j) _

theorem degree_contract {l : List I} (hl : l.Nodup) (hi : i ∈ l) (hx : Degree (some i) p x) :
    Degree (some i) (p-1) (contract l x) := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with h | hi
    · subst j
      exact degree_contract_other l (fun k hk => by simp [(ne_of_mem_of_not_mem hk hj).symm])
        (degree_boundary hx (single i))
    · exact ih hl hi (degree_boundary_other (by simp [ne_of_mem_of_not_mem hi hj]) hx (single j))

theorem contract_liftList {l : List I} (hl : l.Nodup)
    (hx : ∀ j ∈ l, Degree (some j) 1 x) (hc : ∀ j ∈ l, ind j x = 0) :
    contract l (liftList l x) = x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have hg := degree_liftList_other l (fun k hk => by simp [(ne_of_mem_of_not_mem hk hj).symm])
      (hx j (by simp))
    have hz : ind j (liftList l x) = 0 := by rw [ind_liftList hj, hc j (by simp), map_zero]
    rw [contract, liftList, Module.End.mul_apply, Module.End.mul_apply,
      ind_primitive_self j hg (by decide) hz]
    exact ih hl (fun k hk => hx k (List.mem_cons_of_mem _ hk))
      (fun k hk => hc k (List.mem_cons_of_mem _ hk))

/-- Uniform exterior degrees on the independent arguments and a
separate degree for the last argument. -/
def Bidegree (p q : ℕ) (u : Tensor I D) : Prop :=
  Degree none p u ∧ ∀ i, Degree (some i) q u

def Cube (i : I) (x : Tensor I D) : Prop :=
  Degree none 2 x ∧ ∀ j, Degree (some j) (if i = j then 3 else 2) x

theorem primitive_split (i : I) {p : ℕ} (hx : Degree (some i) (p+1) x) :
    x = ind i (primitive i x) + primitive i (ind i x) := by
  have he : projectList (some i) (separate i) univ.toList x = 0 := by
    funext c
    apply projectList_zero
    by_cases hz : c (some i) = ∅
    · exact Or.inl (hx c (by simp [hz]))
    · obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      exact Or.inr ⟨d, by simp, hd⟩
  have hh := fill_identity (some i) (separate i) univ.toList x
  rw [he, sub_zero] at hh
  exact hh.symm

theorem primitive_cube (hx : Bidegree 2 2 x) (i : I) : Cube i (primitive i x) := by
  refine ⟨degree_fill_other (by simp) hx.1 (separate i) _, ?_⟩
  intro j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact degree_fill (hx.2 i) (separate i) _
  · rw [ite_eq_right h]
    exact degree_fill_other (by simp [Ne.symm h]) (hx.2 j) (separate i) _

theorem primitive_ind_type (hx : Bidegree 2 2 x) (i : I) :
    Bidegree 2 2 (primitive i (ind i x)) := by
  refine ⟨degree_fill_other (by simp) (degree_boundary_other (by simp) hx.1 (single i))
    (separate i) _, ?_⟩
  intro j
  by_cases h : i = j
  · subst j
    exact degree_fill (degree_boundary (hx.2 i) (single i)) (separate i) _
  · exact degree_fill_other (by simp [Ne.symm h])
      (degree_boundary_other (by simp [Ne.symm h]) (hx.2 j) (single i)) (separate i) _

theorem kernel_independent {l : List I} (hl : l.Nodup) (hx : Bidegree 2 2 x)
    (hc : contract l x = 0) :
    ∃ z : I → Tensor I D, (∀ i, Cube i (z i)) ∧ x = ∑ i ∈ l.toFinset, ind i (z i) := by
  induction l generalizing x with
  | nil =>
    refine ⟨fun _ => 0, fun i => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    simpa [contract] using hc
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc' : contract l (primitive i (ind i x)) = 0 := by
      rw [contract_primitive hi]
      rw [contract, Module.End.mul_apply] at hc
      rw [hc, map_zero]
    obtain ⟨z,hz,he⟩ := ih hl (primitive_ind_type hx i) hc'
    refine ⟨Function.update z i (primitive i x), ?_, ?_⟩
    · intro k
      by_cases h : k = i
      · subst k
        rw [Function.update_self]
        exact primitive_cube hx _
      · rw [Function.update_of_ne h]; exact hz k
    · rw [List.toFinset_cons, sum_insert (by simpa using hi), Function.update_self]
      refine (primitive_split i (hx.2 i)).trans ?_
      rw [he]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem (List.mem_toFinset.mp hj) hi)]

variable [Fintype I]

/-- Joint evaluation on potential inputs. The last contraction is along
the product of the inverse momentum variables. -/
def onPotentials : Module.End ℝ (Tensor I D) := dep univ * contract univ.toList

theorem contract_transverse (hx : Bidegree p 2 x) :
    Transverse univ p (contract univ.toList x) where
  last := degree_contract_other _ (by simp) hx.1
  grade j := by
    simp only [mem_univ, ite_true]
    exact degree_contract (nodup_toList _) (by simp) (hx.2 j)
  closed j _ := contract_closed (by simp) x

theorem lift_transverse (hx : Transverse univ p x) :
    Bidegree p 2 (liftList univ.toList x) ∧ contract univ.toList (liftList univ.toList x) = x := by
  have hh (i : I) : Degree (some i) 1 x := by simpa using hx.grade i
  exact ⟨⟨degree_liftList_other _ (by simp) hx.last, fun i =>
    degree_liftList (nodup_toList _) (by simp) (hh i)⟩,
    contract_liftList (nodup_toList _) (fun j _ => hh j) (fun j _ => hx.closed j (mem_univ _))⟩

/-- All transverse potential tensors in the stated degree range lift to
face tensors. In four dimensions this covers three or more arguments. -/
theorem lift_potentials (hx : Bidegree 1 1 x) (hc : dep univ x = 0)
    (hi : ∀ i, ind i x = 0) (hd : Fintype.card D < 1 + 2 * Fintype.card I) :
    ∃ y : Tensor I D, Bidegree 2 2 y ∧ onPotentials y = x := by
  have he : Transverse univ 1 x :=
    ⟨hx.1, fun i => by simpa using hx.2 i, fun i _ => hi i⟩
  obtain ⟨z,hz,hz'⟩ := lift_dependent he hc (by decide) (by simpa using hd)
  obtain ⟨h₁,h₂⟩ := lift_transverse hz
  exact ⟨_, h₁, by rw [onPotentials, Module.End.mul_apply, h₂, hz']⟩

/-- A face tensor vanishing on all potential arguments in the given
degree range is a sum of boundaries of cube tensors, one per slot. -/
theorem kernel_potentials (hx : Bidegree 2 2 x) (hc : onPotentials x = 0)
    (hd : Fintype.card D < 2 + 2 * Fintype.card I) :
    ∃ (y : Tensor I D) (z : I → Tensor I D), Bidegree 3 2 y ∧ (∀ i, Cube i (z i)) ∧
      x = dep univ y + ∑ i, ind i (z i) := by
  obtain ⟨u,hu,hu'⟩ := lift_dependent (contract_transverse hx) hc (by decide) (by simpa using hd)
  let y := liftList univ.toList u
  obtain ⟨hy,hy'⟩ := lift_transverse hu
  have ht : Bidegree 2 2 (x - dep univ y) :=
    ⟨hx.1.sub (degree_boundary hy.1 _),
      fun i => (hx.2 i).sub (degree_boundary_other (by simp) (hy.2 i) _)⟩
  have hz : contract univ.toList (x - dep univ y) = 0 := by
    unfold y
    rw [map_sub, ← contract_dep, hy', hu', sub_self]
  obtain ⟨z,hz,he⟩ := kernel_independent (nodup_toList _) ht hz
  refine ⟨y,z,hy,hz,?_⟩
  rw [toList_toFinset] at he
  rw [← he]
  abel

section Pair
variable [Subsingleton I]

theorem onPotentials_one (i : I) (x : Tensor I D) :
    onPotentials x = dep univ (ind i x) := by
  have he : (univ : Finset I) = {i} := by ext k; simp [Subsingleton.elim k i]
  unfold onPotentials
  nth_rw 2 [he]
  simp [contract, Module.End.mul_apply]

/-- At opposite momenta the first-moment test replaces the dimension
inequality for two potential arguments. -/
theorem lift_pair (i : I) (hx : Bidegree 1 1 x) (hc : dep univ x = 0)
    (hi : ind i x = 0) (hm : FirstZero x) :
    ∃ y : Tensor I D, Bidegree 2 2 y ∧ onPotentials y = x := by
  let a := together (D := D) univ i (mem_univ i)
  let b := separate (D := D) i
  have he := pair_degree (show (none : Option I) ≠ some i by simp) a b
    hx.1 (hx.2 i) (by decide)
  refine ⟨_, ⟨he.1, fun j => by rw [Subsingleton.elim j i]; exact he.2⟩, ?_⟩
  rw [onPotentials_one i]
  exact pair_first (by simp) a b (one_reset i) hx.1 (hx.2 i) (by decide) hc hi hm

/-- At opposite momenta the affine test removes the possible constant
tensor in the kernel of the two-potential measurement. -/
theorem kernel_pair (i : I) (hx : Bidegree 2 2 x) (hc : onPotentials x = 0)
    (hm : Vanishes x) :
    ∃ y z : Tensor I D, Bidegree 3 2 y ∧ Bidegree 2 3 z ∧ x = dep univ y + ind i z := by
  rw [onPotentials_one i] at hc
  obtain ⟨y,z,hy₁,hy₂,hz₁,hz₂,he⟩ :=
    kernel_faces (show (none : Option I) ≠ some i by simp)
      (together univ i (mem_univ i)) (separate i) (one_reset i) hx.1 (hx.2 i) hc hm
  exact ⟨y,z,⟨hy₁,fun j => by rw [Subsingleton.elim j i]; exact hy₂⟩,
    ⟨hz₁,fun j => by rw [Subsingleton.elim j i]; exact hz₂⟩,he⟩

end Pair
end Mettapedia.Algebra.Laurent.Momentum
