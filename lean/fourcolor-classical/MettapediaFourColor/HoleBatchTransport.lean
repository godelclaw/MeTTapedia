import MettapediaFourColor.FacialHoleExchange
import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Whole component batches across a hole exchange

A batch is a union of actual components of one colour pair. Its saturation
condition retains the complete field on the surrounding graph. These
operations are used to compare the same recolouring before and after a
unique-colour hole exchange.
-/

namespace FourColor.HoleBatchTransport

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {W : Type*} {H : SimpleGraph W}

/-- Saturation says that no active edge leaves the selected set. -/
structure Batch (C : H.Coloring Color) (a b : Color) where
  support : Set W
  active : ∀ x ∈ support, C x = a ∨ C x = b
  closed : ∀ {x y}, H.Adj x y → (C x = a ∨ C x = b) →
    (C y = a ∨ C y = b) → (x ∈ support ↔ y ∈ support)

namespace Batch

variable {C : H.Coloring Color} {a b : Color} (s : Batch C a b)

def switch : H.Coloring Color := by
  classical
  refine .mk (fun x => if x ∈ s.support then Equiv.swap a b (C x) else C x) ?_
  intro x y edge
  by_cases hx : x ∈ s.support
  · by_cases hy : y ∈ s.support
    · simpa only [ite_eq_left hx,ite_eq_left hy] using
        fun same => C.valid edge ((Equiv.swap a b).injective same)
    · have outside : C y ≠ a ∧ C y ≠ b := by
        constructor <;> intro same <;> apply hy
        · exact (s.closed edge (s.active x hx) (Or.inl same)).mp hx
        · exact (s.closed edge (s.active x hx) (Or.inr same)).mp hx
      rcases s.active x hx with ha | hb
      · simpa [hx,hy,ha] using outside.2.symm
      · simpa [hx,hy,hb] using outside.1.symm
  · by_cases hy : y ∈ s.support
    · have outside : C x ≠ a ∧ C x ≠ b := by
        constructor <;> intro same <;> apply hx
        · exact (s.closed edge.symm (s.active y hy) (Or.inl same)).mp hy
        · exact (s.closed edge.symm (s.active y hy) (Or.inr same)).mp hy
      rcases s.active y hy with ha | hb
      · simpa [hx,hy,ha] using outside.2
      · simpa [hx,hy,hb] using outside.1
    · simpa only [ite_eq_right hx,ite_eq_right hy] using C.valid edge

open Classical in
theorem switch_apply (x : W) :
    s.switch x = if x ∈ s.support then Equiv.swap a b (C x) else C x := rfl

theorem active_iff (x : W) :
    (s.switch x = a ∨ s.switch x = b) ↔ C x = a ∨ C x = b := by
  classical
  by_cases hx : x ∈ s.support
  · rcases s.active x hx with ha | hb
    · simp [switch_apply,hx,ha]
    · simp [switch_apply,hx,hb]
  · simp [switch_apply,hx]

theorem physical [Finite W] : Nonempty (History C s.switch) := by
  let _ := Fintype.ofFinite W
  apply nonempty_history_iff.mpr
  apply C.mem_kempeClosure_of_pointwise_swap s.switch a b
  intro x
  rw [switch_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every selected actual component is selected in full. -/
theorem component_constant (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    {x y : W} (hx : x ∈ C.kempeComponentSet a b K)
    (hy : y ∈ C.kempeComponentSet a b K) :
    x ∈ s.support ↔ y ∈ s.support := by
  obtain ⟨hxa,hxK⟩ := hx
  obtain ⟨hya,hyK⟩ := hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hxK.trans hyK.symm)
  have carries {u v : C.bicoloredSet a b}
      (q : (C.bicoloredSubgraph a b).Walk u v) :
      u.val ∈ s.support ↔ v.val ∈ s.support := by
    induction q with
    | nil => rfl
    | @cons u v z edge rest ih =>
      exact (s.closed edge u.property v.property).trans ih
  exact carries p

open Classical in
/-- If a pointwise pair switch is already known to be proper, its selected
active set is necessarily a union of whole actual components. -/
def ofValidSwitch (C D : H.Coloring Color) (a b : Color) (R : Set W)
    (active : ∀ x ∈ R, C x = a ∨ C x = b)
    (same : ∀ x, D x = if x ∈ R then Equiv.swap a b (C x) else C x) :
    Batch C a b where
  support := R
  active := active
  closed := by
    intro x y edge ax ay
    have opposite : Equiv.swap a b (C x) = C y := by
      rcases ax with hx | hx <;> rcases ay with hy | hy
      · exact False.elim (C.valid edge (hx.trans hy.symm))
      · simp [hx,hy]
      · simp [hx,hy]
      · exact False.elim (C.valid edge (hx.trans hy.symm))
    constructor
    · intro hx
      by_contra hy
      apply D.valid edge
      rw [same x,same y,ite_eq_left hx,ite_eq_right hy]
      exact opposite
    · intro hy
      by_contra hx
      apply D.valid edge
      rw [same x,same y,ite_eq_right hx,ite_eq_left hy]
      exact (Equiv.swap a b).injective (by simpa using opposite)

theorem ofValidSwitch_switch (C D : H.Coloring Color) (a b : Color) (R : Set W)
    (active : ∀ x ∈ R, C x = a ∨ C x = b) (same) :
    (ofValidSwitch C D a b R active same).switch = D := by
  apply DFunLike.ext
  intro x
  exact (same x).symm

end Batch

private theorem first_tail {u v : W} (p : H.Walk u v) (simple : p.IsPath)
    (apart : u ≠ v) :
    ∃ z, ∃ _edge : H.Adj u z, ∃ rest : H.Walk z v,
      (∀ w ∈ rest.support, w ≠ u) ∧ rest.support ⊆ p.support := by
  cases p with
  | nil => exact False.elim (apart rfl)
  | cons edge rest =>
    have avoids := (Walk.cons_isPath_iff edge rest).mp simple |>.2
    exact ⟨_,edge,rest,fun w mem same => avoids (same ▸ mem),
      rest.support_subset_support_cons edge⟩

section Exchange

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {hole : V}
  (C : (FacialHoleExchange.Deleted G hole).Coloring Color)
  (next : {v : V // v ≠ hole})
  (unique : ∀ x : {v : V // v ≠ hole}, G.Adj hole x → C x = C next → x = next)
  (b : Color)

abbrev moved := FacialHoleExchange.exchange C next unique

def rootComponent : (C.bicoloredSubgraph (C next) b).ConnectedComponent :=
  (C.bicoloredSubgraph (C next) b).connectedComponentMk ⟨next,Or.inl rfl⟩

def cluster := C.kempeComponentSet (C next) b (rootComponent C next b)

omit [DecidableEq V] in
theorem next_mem_cluster : next ∈ cluster C next b :=
  C.mem_kempeComponentSet_self (Or.inl rfl)

omit [DecidableEq V] in
theorem cluster_active {x} (hx : x ∈ cluster C next b) : C x = C next ∨ C x = b :=
  C.mem_bicoloredSet_of_mem_kempeComponentSet hx

omit [DecidableEq V] in
theorem cluster_edge {x y : {v : V // v ≠ hole}}
    (edge : G.Adj x.val y.val) (ax : C x = C next ∨ C x = b)
    (ay : C y = C next ∨ C y = b) :
    x ∈ cluster C next b ↔ y ∈ cluster C next b :=
  ⟨fun hx => C.mem_kempeComponentSet_of_adj hx edge ay,
    fun hy => C.mem_kempeComponentSet_of_adj hy edge.symm ax⟩

variable (T : Batch (moved C next unique) (C next) b)

open Classical in
/-- The old component through the departing vertex uses the new hole's
selection bit. Every other old component retains the target's choice. -/
def sourceBatch : Batch C (C next) b where
  support := {x | if x ∈ cluster C next b then
    (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support
    else ∃ hx : x.val ≠ next.val, ⟨x.val,hx⟩ ∈ T.support}
  active := by
    intro x selected
    by_cases hx : x ∈ cluster C next b
    · exact cluster_active C next b hx
    · change (if x ∈ cluster C next b then _ else _) at selected
      obtain ⟨hn,ht⟩ := ite_eq_right hx ▸ selected
      have same := FacialHoleExchange.exchange_retains C next unique x.val x.property hn
      simpa only [moved,same] using T.active ⟨x.val,hn⟩ ht
  closed := by
    intro x y edge ax ay
    have together := cluster_edge C next b edge ax ay
    by_cases hx : x ∈ cluster C next b
    · have hy := together.mp hx
      simp only [Set.mem_ofPred_eq,ite_eq_left hx,ite_eq_left hy]
    · have hy : y ∉ cluster C next b := fun mem => hx (together.mpr mem)
      have nx : x.val ≠ next.val := fun same =>
        hx ((Subtype.ext same).symm ▸ next_mem_cluster C next b)
      have ny : y.val ≠ next.val := fun same =>
        hy ((Subtype.ext same).symm ▸ next_mem_cluster C next b)
      have sx := FacialHoleExchange.exchange_retains C next unique x.val x.property nx
      have sy := FacialHoleExchange.exchange_retains C next unique y.val y.property ny
      have ax' : moved C next unique ⟨x.val,nx⟩ = C next ∨
          moved C next unique ⟨x.val,nx⟩ = b := by simpa only [moved,sx] using ax
      have ay' : moved C next unique ⟨y.val,ny⟩ = C next ∨
          moved C next unique ⟨y.val,ny⟩ = b := by simpa only [moved,sy] using ay
      have closed := T.closed (x := ⟨x.val,nx⟩) (y := ⟨y.val,ny⟩) edge ax' ay'
      change (if x ∈ cluster C next b then _ else _) ↔
        (if y ∈ cluster C next b then _ else _)
      rw [ite_eq_right hx,ite_eq_right hy]
      exact ⟨fun ⟨_,mem⟩ => ⟨ny,closed.mp mem⟩,
        fun ⟨_,mem⟩ => ⟨nx,closed.mpr mem⟩⟩

theorem source_mem_next :
    next ∈ (sourceBatch C next unique b T).support ↔
      (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support := by
  classical
  change (if next ∈ cluster C next b then _ else _) ↔ _
  rw [ite_eq_left (next_mem_cluster C next b)]

/-- Every active neighbour of the old hole has the same source selection
bit as the departing vertex. Thus the original exchange remains valid. -/
theorem source_mem_of_adj {x : {v : V // v ≠ hole}} (edge : G.Adj hole x)
    (active : C x = C next ∨ C x = b) :
    x ∈ (sourceBatch C next unique b T).support ↔
      (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support := by
  classical
  by_cases inside : x ∈ cluster C next b
  · change (if x ∈ cluster C next b then _ else _) ↔ _
    rw [ite_eq_left inside]
  · have kept : x.val ≠ next.val := fun same =>
      inside ((Subtype.ext same).symm ▸ next_mem_cluster C next b)
    have retained := FacialHoleExchange.exchange_retains C next unique x.val x.property kept
    have ax : moved C next unique ⟨x.val,kept⟩ = C next ∨
        moved C next unique ⟨x.val,kept⟩ = b := by
      rw [retained]
      exact active
    have ah : moved C next unique ⟨hole,next.property.symm⟩ = C next ∨
        moved C next unique ⟨hole,next.property.symm⟩ = b :=
      Or.inl (FacialHoleExchange.exchange_hole C next unique)
    have together := T.closed (x := ⟨x.val,kept⟩)
      (y := ⟨hole,next.property.symm⟩) edge.symm ax ah
    change (if x ∈ cluster C next b then _ else _) ↔ _
    rw [ite_eq_right inside]
    exact ⟨fun ⟨_,mem⟩ => together.mp mem,fun mem => ⟨kept,together.mpr mem⟩⟩

theorem source_unique :
    ∀ x : {v : V // v ≠ hole}, G.Adj hole x →
      (sourceBatch C next unique b T).switch x =
        (sourceBatch C next unique b T).switch next → x = next := by
  classical
  intro x edge same
  let S := sourceBatch C next unique b T
  change S.switch x = S.switch next at same
  have an : S.switch next = C next ∨ S.switch next = b :=
    (S.active_iff next).mpr (Or.inl rfl)
  have ax : C x = C next ∨ C x = b := (S.active_iff x).mp (same ▸ an)
  have together : x ∈ S.support ↔ next ∈ S.support :=
    (source_mem_of_adj C next unique b T edge ax).trans
      (source_mem_next C next unique b T).symm
  apply unique x edge
  by_cases mem : next ∈ S.support
  · have mx := together.mpr mem
    rw [Batch.switch_apply,Batch.switch_apply,ite_eq_left mx,ite_eq_left mem] at same
    exact (Equiv.swap (C next) b).injective same
  · have mx : x ∉ S.support := fun h => mem (together.mp h)
    rw [Batch.switch_apply,Batch.switch_apply,ite_eq_right mx,ite_eq_right mem] at same
    exact same

abbrev prepared := FacialHoleExchange.exchange (sourceBatch C next unique b T).switch
  next (source_unique C next unique b T)

/-- The remaining vertices lie in the old component through `next`, and
their target selection differs from the new hole's selection. -/
def correctionSupport : Set {v : V // v ≠ next.val} :=
  {x | ∃ old : x.val ≠ hole, ⟨x.val,old⟩ ∈ cluster C next b ∧
    (x ∈ T.support ↔ (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∉ T.support)}

theorem correction_active : ∀ x ∈ correctionSupport C next unique b T,
    prepared C next unique b T x = C next ∨ prepared C next unique b T x = b := by
  intro x selected
  obtain ⟨old,inside,_⟩ := selected
  have keep : prepared C next unique b T x =
      (sourceBatch C next unique b T).switch ⟨x.val,old⟩ :=
    FacialHoleExchange.exchange_retains _ _ _ x.val old x.property
  rw [keep]
  exact ((sourceBatch C next unique b T).active_iff ⟨x.val,old⟩).mpr
    (cluster_active C next b inside)

open Classical in
theorem correction_switch_pointwise (x : {v : V // v ≠ next.val}) :
    T.switch x = if x ∈ correctionSupport C next unique b T then
      Equiv.swap (C next) b (prepared C next unique b T x)
      else prepared C next unique b T x := by
  by_cases old : x.val = hole
  · have xe : x = ⟨hole,next.property.symm⟩ := Subtype.ext old
    subst x
    have outside : (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∉
        correctionSupport C next unique b T := by
      rintro ⟨notHole,_,_⟩
      exact notHole rfl
    rw [ite_eq_right outside,FacialHoleExchange.exchange_hole,Batch.switch_apply,
      FacialHoleExchange.exchange_hole,Batch.switch_apply]
    have same := source_mem_next C next unique b T
    by_cases mem : (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support
    · rw [ite_eq_left mem,ite_eq_left (same.mpr mem)]
    · rw [ite_eq_right mem,ite_eq_right (fun h => mem (same.mp h))]
  · have val : moved C next unique x = C ⟨x.val,old⟩ :=
      FacialHoleExchange.exchange_retains C next unique x.val old x.property
    have val' : prepared C next unique b T x =
        (sourceBatch C next unique b T).switch ⟨x.val,old⟩ := FacialHoleExchange.exchange_retains
      (sourceBatch C next unique b T).switch next
      (source_unique C next unique b T) x.val old x.property
    rw [Batch.switch_apply,val, val',Batch.switch_apply]
    by_cases inside : (⟨x.val,old⟩ : {v : V // v ≠ hole}) ∈ cluster C next b <;>
      by_cases target : x ∈ T.support <;>
      by_cases atHole : (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support <;>
      simp [correctionSupport,sourceBatch,inside,target,atHole,old,x.property,
        Equiv.swap_apply_self]

def correctionBatch : Batch (prepared C next unique b T) (C next) b :=
  Batch.ofValidSwitch _ T.switch _ _ (correctionSupport C next unique b T)
    (correction_active C next unique b T) (correction_switch_pointwise C next unique b T)

/-- Equality is of complete partial fields, including the same exterior. -/
theorem batch_transport : (correctionBatch C next unique b T).switch = T.switch :=
  Batch.ofValidSwitch_switch _ _ _ _ _ _ _

theorem prepared_active_iff (x : {v : V // v ≠ next.val}) (old : x.val ≠ hole) :
    (prepared C next unique b T x = C next ∨ prepared C next unique b T x = b) ↔
      C ⟨x.val,old⟩ = C next ∨ C ⟨x.val,old⟩ = b := by
  have same : prepared C next unique b T x =
      (sourceBatch C next unique b T).switch ⟨x.val,old⟩ :=
    FacialHoleExchange.exchange_retains _ _ _ x.val old x.property
  rw [same]
  exact (sourceBatch C next unique b T).active_iff _

/-- An old two-colour path avoiding both hole positions remains a path
in the new two-colour graph after the source batch. -/
theorem common_reachable {u v : {v : V // v ≠ hole}}
    (p : (FacialHoleExchange.Deleted G hole).Walk u v)
    (kept : ∀ z ∈ p.support, z.val ≠ next.val)
    (active : ∀ z ∈ p.support, C z = C next ∨ C z = b) :
    ∃ au av, (prepared C next unique b T).bicoloredSubgraph (C next) b |>.Reachable
      ⟨⟨u.val,kept u p.start_mem_support⟩,au⟩
      ⟨⟨v.val,kept v p.end_mem_support⟩,av⟩ := by
  let U : Set {v : V // v ≠ hole} :=
    {z | z.val ≠ next.val ∧ (C z = C next ∨ C z = b)}
  have whole : ∀ z ∈ p.support, z ∈ U := fun z mem => ⟨kept z mem,active z mem⟩
  let read : ((FacialHoleExchange.Deleted G hole).induce U) →g
      (prepared C next unique b T).bicoloredSubgraph (C next) b :=
    ⟨fun z => ⟨⟨z.val.val,z.property.1⟩,
      (prepared_active_iff C next unique b T _ z.val.property).mpr z.property.2⟩,
      fun edge => edge⟩
  exact ⟨_,_,((p.induce U whole).map read).reachable⟩

/-- Every nonempty correction is attached to an old `b`-neighbour of
the departing vertex which is not adjacent to the old hole. -/
theorem correction_root {x : {v : V // v ≠ next.val}}
    (selected : x ∈ (correctionBatch C next unique b T).support) :
    ∃ z : {v : V // v ≠ hole}, ∃ kept : z.val ≠ next.val,
      G.Adj next.val z.val ∧ C z = b ∧ ¬ G.Adj hole z.val ∧
      ∃ az ax, ((prepared C next unique b T).bicoloredSubgraph (C next) b).Reachable
        ⟨⟨z.val,kept⟩,az⟩ ⟨x,ax⟩ := by
  have saved := selected
  obtain ⟨old,inside,_⟩ := selected
  obtain ⟨walk,whole⟩ := FacialComponentBoundary.component_walk C (C next) b
    (rootComponent C next b) (next_mem_cluster C next b) inside
  have simple := walk.toPath.property
  have pathWhole : ∀ z ∈ (walk.toPath : (FacialHoleExchange.Deleted G hole).Walk
      next ⟨x.val,old⟩).support, z ∈ cluster C next b :=
    fun z mem => whole z (walk.support_toPath_subset_support mem)
  have apart : next ≠ (⟨x.val,old⟩ : {v : V // v ≠ hole}) :=
    fun same => x.property (congrArg Subtype.val same).symm
  obtain ⟨z,edge,rest,avoid,subset⟩ :=
    first_tail (walk.toPath : (FacialHoleExchange.Deleted G hole).Walk next ⟨x.val,old⟩)
      simple apart
  have kept : ∀ w ∈ rest.support, w.val ≠ next.val := by
    intro w mem same
    exact avoid w mem (Subtype.ext same)
  have active : ∀ w ∈ rest.support, C w = C next ∨ C w = b := by
    intro w mem
    exact cluster_active C next b (pathWhole w (subset mem))
  have zactive := active z rest.start_mem_support
  have col : C z = b := zactive.resolve_left (C.valid edge).symm
  obtain ⟨az,ax,reach⟩ := common_reachable C next unique b T rest kept active
  have zSelected : (⟨z.val,kept z rest.start_mem_support⟩ : {v : V // v ≠ next.val}) ∈
      (correctionBatch C next unique b T).support := by
    have same := (correctionBatch C next unique b T).component_constant
      (((prepared C next unique b T).bicoloredSubgraph (C next) b).connectedComponentMk ⟨x,ax⟩)
      (x := ⟨z.val,kept z rest.start_mem_support⟩) (y := x)
      ⟨az,ConnectedComponent.sound reach⟩ ⟨ax,rfl⟩
    exact same.mpr saved
  have noEdge : ¬ G.Adj hole z.val := by
    intro adjacent
    obtain ⟨_,_,bits⟩ := zSelected
    have vz : moved C next unique ⟨z.val,kept z rest.start_mem_support⟩ = b :=
      (FacialHoleExchange.exchange_retains C next unique z.val z.property
        (kept z rest.start_mem_support)).trans col
    have same := T.closed (x := ⟨z.val,kept z rest.start_mem_support⟩)
      (y := ⟨hole,next.property.symm⟩) adjacent.symm
      (Or.inr vz) (Or.inl (FacialHoleExchange.exchange_hole C next unique))
    by_cases hit : (⟨hole,next.property.symm⟩ : {v : V // v ≠ next.val}) ∈ T.support
    · exact (bits.mp (same.mpr hit)) hit
    · exact hit (same.mp (bits.mpr hit))
  exact ⟨z,kept z rest.start_mem_support,edge,col,noEdge,az,ax,reach⟩

theorem correction_one_component
    (one : ∀ u v : {v : V // v ≠ hole}, G.Adj next.val u → G.Adj next.val v →
      C u = b → C v = b → ¬ G.Adj hole u → ¬ G.Adj hole v → u = v) :
    (correctionBatch C next unique b T).support = ∅ ∨
      ∃ K : ((prepared C next unique b T).bicoloredSubgraph (C next) b).ConnectedComponent,
        (correctionBatch C next unique b T).support =
          (prepared C next unique b T).kempeComponentSet (C next) b K := by
  classical
  let R := correctionBatch C next unique b T
  by_cases empty : R.support = ∅
  · exact Or.inl empty
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
    let K := ((prepared C next unique b T).bicoloredSubgraph (C next) b).connectedComponentMk
      ⟨x,R.active x hx⟩
    have xK : x ∈ (prepared C next unique b T).kempeComponentSet (C next) b K :=
      ⟨R.active x hx,rfl⟩
    refine Or.inr ⟨K,Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨z,kz,ez,cz,nz,az,ax,rx⟩ := correction_root C next unique b T hx
      obtain ⟨w,kw,ew,cw,nw,aw,ay,ry⟩ := correction_root C next unique b T hy
      have same : w = z := one w z ew ez cw cz nw nz
      subst w
      exact ⟨ay,ConnectedComponent.sound (ry.symm.trans rx)⟩
    · intro y hy
      exact (R.component_constant K hy xK).mpr hx

theorem transport_at_most_one
    (one : ∀ u v : {v : V // v ≠ hole}, G.Adj next.val u → G.Adj next.val v →
      C u = b → C v = b → ¬ G.Adj hole u → ¬ G.Adj hole v → u = v) :
    prepared C next unique b T = T.switch ∨
      ∃ K : ((prepared C next unique b T).bicoloredSubgraph (C next) b).ConnectedComponent,
        (prepared C next unique b T).swapOnKempeComponent (C next) b K = T.switch := by
  classical
  have same := batch_transport C next unique b T
  rcases correction_one_component C next unique b T one with empty | ⟨K,component⟩
  · left
    apply DFunLike.ext
    intro x
    have val := congrArg (fun field => field x) same
    simpa only [Batch.switch_apply,empty,Set.mem_empty_iff_false,ite_false] using val
  · right
    refine ⟨K,?_⟩
    apply DFunLike.ext
    intro x
    have val := congrArg (fun field => field x) same
    by_cases hit : x ∈ (prepared C next unique b T).kempeComponentSet (C next) b K
    · rw [SimpleGraph.Coloring.swapOnKempeComponent_apply_of_mem _ hit]
      simpa only [Batch.switch_apply,component,ite_eq_left hit] using val
    · rw [SimpleGraph.Coloring.swapOnKempeComponent_apply_of_not_mem _ hit]
      simpa only [Batch.switch_apply,component,ite_eq_right hit] using val

end Exchange

section FacialFive

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Away from one port, the two possible neighbours not adjacent to it
are consecutive ports of the complete facial five-star. -/
theorem five_attachment_clique (s : FacialHoleExchange.Star data 5)
    (tri : ExceptionalOverlap.Triangular data) {u v : V}
    (eu : G.Adj s.centre u) (ev : G.Adj s.centre v)
    (uh : u ≠ (s.port 0).val) (vh : v ≠ (s.port 0).val)
    (nu : ¬ G.Adj (s.port 0).val u) (nv : ¬ G.Adj (s.port 0).val v)
    (apart : u ≠ v) : G.Adj u v := by
  obtain ⟨i,rfl⟩ := s.cover u eu
  obtain ⟨j,rfl⟩ := s.cover v ev
  have middle (k : Fin 5) (out : (s.port k).val ≠ (s.port 0).val)
      (notAdjacent : ¬ G.Adj (s.port 0).val (s.port k).val) : k = 2 ∨ k = 3 := by
    fin_cases k
    · exact False.elim (out rfl)
    · exact False.elim (notAdjacent (s.ring tri 0))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (notAdjacent (s.ring tri 4).symm)
  rcases middle i uh nu with rfl | rfl <;> rcases middle j vh nv with rfl | rfl
  · exact False.elim (apart rfl)
  · exact s.ring tri 2
  · exact (s.ring tri 2).symm
  · exact False.elim (apart rfl)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A complete facial five-star supplies the one-correction bound for an
arbitrary target batch. No favourable exterior component is assumed. -/
theorem five_transport {hole : V}
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color)
    (next : {v : V // v ≠ hole})
    (unique : ∀ x : {v : V // v ≠ hole}, G.Adj hole x → C x = C next → x = next)
    (s : FacialHoleExchange.Star data 5) (tri : ExceptionalOverlap.Triangular data)
    (centre : s.centre = next.val) (first : (s.port 0).val = hole)
    (b : Color) (T : Batch (moved C next unique) (C next) b) :
    prepared C next unique b T = T.switch ∨
      ∃ K : ((prepared C next unique b T).bicoloredSubgraph (C next) b).ConnectedComponent,
        (prepared C next unique b T).swapOnKempeComponent (C next) b K = T.switch := by
  apply transport_at_most_one C next unique b T
  intro u v eu ev cu cv nu nv
  by_contra apart
  have diff : u.val ≠ v.val := fun eq => apart (Subtype.ext eq)
  have edge : G.Adj u.val v.val := five_attachment_clique s tri
    (centre.symm ▸ eu) (centre.symm ▸ ev)
    (first.symm ▸ u.property) (first.symm ▸ v.property)
    (first.symm ▸ nu) (first.symm ▸ nv) diff
  exact C.valid edge (cu.trans cv.symm)

omit [Fintype V] [DecidableRel G.Adj] in
/-- The residual is an ordinary physical history of length at most one. -/
theorem five_transport_history {hole : V}
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color)
    (next : {v : V // v ≠ hole})
    (unique : ∀ x : {v : V // v ≠ hole}, G.Adj hole x → C x = C next → x = next)
    (s : FacialHoleExchange.Star data 5) (tri : ExceptionalOverlap.Triangular data)
    (centre : s.centre = next.val) (first : (s.port 0).val = hole)
    (b : Color) (T : Batch (moved C next unique) (C next) b) :
    ∃ h : History (prepared C next unique b T) T.switch, h.length ≤ 1 := by
  rcases five_transport C next unique s tri centre first b T with same | ⟨K,same⟩
  · have witness : ∃ h : History (prepared C next unique b T) (prepared C next unique b T),
        h.length ≤ 1 := ⟨.refl _,Nat.zero_le _⟩
    exact Eq.mp (congrArg (fun D => ∃ h : History (prepared C next unique b T) D,
      h.length ≤ 1) same) witness
  · have witness : ∃ h : History (prepared C next unique b T)
        ((prepared C next unique b T).swapOnKempeComponent (C next) b K),
        h.length ≤ 1 := ⟨.cons (.switch _ _ _ K) (.refl _),le_rfl⟩
    exact Eq.mp (congrArg (fun D => ∃ h : History (prepared C next unique b T) D,
      h.length ≤ 1) same) witness

end FacialFive

end
end FourColor.HoleBatchTransport
