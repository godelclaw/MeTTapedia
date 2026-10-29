import MettapediaFourColor.FacialHoleExamples
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A capped strip whose core needs all four colours

This fourteen-vertex sphere contains the exact five-vertex core of the
three-triangle capped strip. A proper field with its middle vertex deleted
uses two colours on the remaining core. Every complete colouring uses all
four core colours, even when the exterior may be recoloured arbitrarily.

Two actual component switches followed by a literal fill repair the field.
Thus the example excludes a three-colour-core finishing domain, not strip
reducibility. Its exterior has degree-four vertices and is not a minimal
counterexample fixture. A strategy allowing a potential decrease in its
final completed step is not excluded.
-/

namespace FourColor.StripCoreColourObstruction

open Color SimpleGraph FacialHoleExchange
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

def stars : Fin 14 → List (Fin 14) :=
  ![[1,9,11,8,6], [0,6,2,9], [1,6,5,4,3,10,9], [2,4,13,10],
    [2,5,13,3], [2,6,12,13,4], [0,8,7,12,5,2,1], [6,8,11,12],
    [0,11,7,6], [0,1,2,10,11], [2,3,13,12,11,9],
    [0,9,10,12,7,8], [5,6,7,11,10,13], [3,4,5,12,10]]

private theorem symmetric : ∀ u v, v ∈ stars u → u ∈ stars v := by
  decide +kernel
private theorem loopless : ∀ v, v ∉ stars v := by decide +kernel
def graph : SimpleGraph (Fin 14) where
  Adj u v := v ∈ stars u
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 14 × Fin 14) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

def tour : List (Fin 14) := [0,1,2,3,4,5,6,7,8,11,9,10,12,13]
theorem connected : graph.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel)
    (by decide +kernel : tour.IsChain graph.Adj)
  have reach (v : Fin 14) : graph.Reachable 0 v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using
      (by decide +kernel : ∀ v : Fin 14, v ∈ tour) v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem darts : Nat.card graph.Dart = 72 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])

def core : Fin 5 → Fin 14 := ![9,10,11,12,13]
theorem same_core_stars : ∀ i,
    (stars (core i)).map Fin.castSucc =
      FacialHoleExamples.straightStars (core i).castSucc := by
  decide +kernel
theorem core_profile : ∀ i, (stars (core i)).length =
    if i=0 ∨ i=4 then 5 else 6 := by decide +kernel
theorem exterior_degree_four : (stars 1).length = 4 := by decide +kernel

private theorem fourth_unique : ∀ a b c d e : Color,
    a ≠ b → a ≠ c → b ≠ c →
    d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → d = e := by
  intro a b c d e hab hac hbc hda hdb hdc hea heb hec
  cases a <;> cases b <;> cases c <;> simp_all <;>
    cases d <;> simp_all <;> cases e <;> simp_all
private theorem missing_three : ∀ a b c : Color,
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide +kernel

/-- A symbolic four-colour argument; no list of graph colourings is used. -/
theorem no_equal_rails (C : graph.Coloring Color) :
    ¬ (C 9 = C 12 ∧ C 11 = C 13) := by
  rintro ⟨left,right⟩
  have diff (u v : Fin 14) (edge : graph.Adj u v) : C u ≠ C v := C.valid edge
  have ab := diff 9 11 (by decide +kernel)
  have a_t := diff 9 10 (by decide +kernel)
  have bt := diff 11 10 (by decide +kernel)
  obtain ⟨d,da,db,dt⟩ := missing_three (C 9) (C 11) (C 10)
  have six_a : C 6 ≠ C 9 := by
    simpa only [left] using diff 6 12 (by decide +kernel)
  have six_b : C 6 ≠ C 11 := by
    intro same
    have two_d : C 2 = d := fourth_unique (C 9) (C 10) (C 11) (C 2) d
      a_t ab bt.symm (diff 2 9 (by decide +kernel))
      (diff 2 10 (by decide +kernel))
      (by simpa only [same] using diff 2 6 (by decide +kernel)) da dt db
    have five_t : C 5 = C 10 := fourth_unique (C 9) (C 11) d (C 5) (C 10)
      ab da.symm db.symm
      (by simpa only [left] using diff 5 12 (by decide +kernel))
      (by simpa only [right] using diff 5 13 (by decide +kernel))
      (by simpa only [two_d] using diff 5 2 (by decide +kernel)) a_t.symm bt.symm dt.symm
    have four_a : C 4 = C 9 := fourth_unique (C 11) (C 10) d (C 4) (C 9)
      bt db.symm dt.symm
      (by simpa only [right] using diff 4 13 (by decide +kernel))
      (by simpa only [five_t] using diff 4 5 (by decide +kernel))
      (by simpa only [two_d] using diff 4 2 (by decide +kernel)) ab a_t da.symm
    have three_a : C 3 = C 9 := fourth_unique (C 11) (C 10) d (C 3) (C 9)
      bt db.symm dt.symm
      (by simpa only [right] using diff 3 13 (by decide +kernel))
      (diff 3 10 (by decide +kernel))
      (by simpa only [two_d] using diff 3 2 (by decide +kernel)) ab a_t da.symm
    exact diff 3 4 (by decide +kernel) (three_a.trans four_a.symm)
  have five_a : C 5 ≠ C 9 := by
    simpa only [left] using diff 5 12 (by decide +kernel)
  have five_b : C 5 ≠ C 11 := by
    simpa only [right] using diff 5 13 (by decide +kernel)
  have zero_five : C 0 = C 5 := fourth_unique (C 9) (C 11) (C 6) (C 0) (C 5)
    ab six_a.symm six_b.symm (diff 0 9 (by decide +kernel))
    (diff 0 11 (by decide +kernel)) (diff 0 6 (by decide +kernel))
    five_a five_b (diff 5 6 (by decide +kernel))
  have two_b : C 2 = C 11 := fourth_unique (C 9) (C 6) (C 5) (C 2) (C 11)
    six_a.symm five_a.symm (diff 6 5 (by decide +kernel))
    (diff 2 9 (by decide +kernel)) (diff 2 6 (by decide +kernel))
    (diff 2 5 (by decide +kernel)) ab.symm six_b.symm five_b.symm
  have one_b : C 1 = C 11 := fourth_unique (C 9) (C 6) (C 5) (C 1) (C 11)
    six_a.symm five_a.symm (diff 6 5 (by decide +kernel))
    (diff 1 9 (by decide +kernel)) (diff 1 6 (by decide +kernel))
    (by simpa only [zero_five] using diff 1 0 (by decide +kernel))
    ab.symm six_b.symm five_b.symm
  exact diff 1 2 (by decide +kernel) (one_b.trans two_b.symm)

theorem all_core_colours (C : graph.Coloring Color) (c : Color) :
    ∃ i, C (core i) = c := by
  by_contra absent
  push Not at absent
  have diff (u v : Fin 14) (edge : graph.Adj u v) : C u ≠ C v := C.valid edge
  have m9 : C 9 ≠ c := absent 0
  have m10 : C 10 ≠ c := absent 1
  have m11 : C 11 ≠ c := absent 2
  have m12 : C 12 ≠ c := absent 3
  have m13 : C 13 ≠ c := absent 4
  have left : C 9 = C 12 := fourth_unique (C 10) (C 11) c (C 9) (C 12)
    (diff 10 11 (by decide +kernel)) m10 m11
    (diff 9 10 (by decide +kernel)) (diff 9 11 (by decide +kernel)) m9
    (diff 12 10 (by decide +kernel)) (diff 12 11 (by decide +kernel)) m12
  have right : C 11 = C 13 := fourth_unique (C 10) (C 12) c (C 11) (C 13)
    (diff 10 12 (by decide +kernel)) m10 m12
    (diff 11 10 (by decide +kernel)) (diff 11 12 (by decide +kernel)) m11
    (diff 13 10 (by decide +kernel)) (diff 13 12 (by decide +kernel)) m13
  exact no_equal_rails C ⟨left,right⟩

/-- A partial field confined to two core colours cannot be the literal
last field before filling. The exterior colours are otherwise unrestricted. -/
theorem no_two_core_literal_fill (D : (FacialHoleExchange.Deleted graph 10).Coloring Color)
    (a b : Color)
    (two : ∀ i (h : core i ≠ 10), D ⟨core i, h⟩ = a ∨ D ⟨core i, h⟩ = b) :
    ¬ ∃ C : graph.Coloring Color,
      ∀ v : {v : Fin 14 // v ≠ 10}, C v = D v := by
  rintro ⟨C,agree⟩
  obtain ⟨d,da,db,dh⟩ := missing_three a b (C 10)
  obtain ⟨i,hit⟩ := all_core_colours C d
  by_cases h : core i = 10
  · exact dh (by simpa only [h] using hit.symm)
  · have same : d = D ⟨core i, h⟩ := hit.symm.trans (agree ⟨core i,h⟩)
    rcases two i h with left | right
    · exact da (same.trans left)
    · exact db (same.trans right)

def deletedGraph : SimpleGraph (Fin 13) := graph.comap (10 : Fin 14).succAbove
instance : DecidableRel deletedGraph.Adj := by unfold deletedGraph; infer_instance
def deletion : deletedGraph ≃g FacialHoleExchange.Deleted graph 10 where
  toEquiv := finSuccAboveEquiv 10
  map_rel_iff' := by rfl
def values : Fin 3 → Fin 14 → Color :=
  ![![c0,c1,c0,c1,c2,c1,c3,c0,c1,c2,c0,c3,c2,c3],
    ![c2,c1,c2,c1,c0,c1,c3,c0,c1,c0,c0,c3,c2,c3],
    ![c2,c0,c2,c1,c0,c1,c3,c0,c1,c1,c0,c3,c2,c3]]
def field (i : Fin 3) : deletedGraph.Coloring Color :=
  .mk (fun v => values i ((10 : Fin 14).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ i u v, deletedGraph.Adj u v →
      values i ((10 : Fin 14).succAbove u) ≠
        values i ((10 : Fin 14).succAbove v)) i u v edge)
theorem initial_two_core : ∀ i, core i ≠ 10 →
    values 0 (core i) = c2 ∨ values 0 (core i) = c3 := by decide +kernel

def native_field (i : Fin 3) : (FacialHoleExchange.Deleted graph 10).Coloring Color :=
  (field i).comp deletion.symm.toHom
theorem native_field_eval (i : Fin 3) (v : {v : Fin 14 // v ≠ 10}) :
    native_field i v = values i v := by
  change values i ((10 : Fin 14).succAbove (deletion.symm v)) = values i v
  have same := congrArg Subtype.val (deletion.apply_symm_apply v)
  exact congrArg (values i) same
theorem native_initial_cannot_fill :
    ¬ ∃ C : graph.Coloring Color,
      ∀ v : {v : Fin 14 // v ≠ 10}, C v = native_field 0 v := by
  apply no_two_core_literal_fill (native_field 0) c2 c3
  intro i h
  simpa only [native_field_eval] using initial_two_core i h

private def pairs : Fin 2 → Color × Color := ![(c0,c2),(c0,c1)]
private def roots : Fin 2 → Fin 13 := ![0,1]
private def chains : Fin 2 → List (Fin 13) := ![[0,9,2,4,2,9,0],[1,9,1]]
private theorem switches_checked : ∀ i,
    roots i ∈ chains i ∧ (chains i).IsChain deletedGraph.Adj ∧
      (∀ x ∈ chains i, field i.castSucc x = (pairs i).1 ∨
        field i.castSucc x = (pairs i).2) ∧
      (∀ x ∈ chains i, ∀ y, deletedGraph.Adj x y →
        (field i.castSucc y = (pairs i).1 ∨ field i.castSucc y = (pairs i).2) →
          y ∈ chains i) := by decide +kernel

noncomputable def physical_step (i : Fin 2) : Step (field i.castSucc) (field i.succ) := by
  let C := field i.castSucc
  have active := (switches_checked i).2.2.1 (roots i) (switches_checked i).1
  let K := (C.bicoloredSubgraph (pairs i).1 (pairs i).2).connectedComponentMk
    ⟨roots i,active⟩
  have same : C.swapOnKempeComponent (pairs i).1 (pairs i).2 K = field i.succ := by
    apply DFunLike.ext
    intro v
    rw [C.swap_apply_of_chain (pairs i).1 (pairs i).2 K (chains i)
      (switches_checked i).2.1 (switches_checked i).2.2.1
      (switches_checked i).2.2.2 (switches_checked i).1
      (C.mem_kempeComponentSet_self active) v]
    exact (by decide +kernel : ∀ i v, (if v ∈ chains i then
      Equiv.swap (pairs i).1 (pairs i).2 (field i.castSucc v)
        else field i.castSucc v) = field i.succ v) i v
  exact cast (congrArg (Step C) same) (Step.switch C (pairs i).1 (pairs i).2 K)

noncomputable def repair_history : History (field 0) (field 2) :=
  .cons (physical_step 0) (.cons (physical_step 1) (.refl _))
theorem repair_length : repair_history.length = 2 := rfl
def whole : graph.Coloring Color :=
  .mk (values 2) (fun {u v} edge =>
    (by decide +kernel : ∀ u v, graph.Adj u v → values 2 u ≠ values 2 v) u v edge)
theorem literal_finish : ∀ v, whole ((10 : Fin 14).succAbove v) = field 2 v := by
  decide +kernel

end FourColor.StripCoreColourObstruction
