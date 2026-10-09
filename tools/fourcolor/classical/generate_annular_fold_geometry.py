#!/usr/bin/env python3
"""Emit small, untrusted geometry charts for the first grown residual cap.

The original cap face order is retained. Five neighbour identifications and
four joint identifications have elimination orders. Lean verifies their edge
maps and constructs colouring witnesses structurally; no colour table or
recolouring search is emitted.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import networkx as nx

from check_stopped_residual_corridor import class_check, sewing
from check_stopped_row_c32_selector import byte_word
from check_stopped_six_port_geometry import face_cycles
from generate_dual_truncate_certificates import byte_table, paged_table, u16

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MAIN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
CLASSICAL = ROOT / 'lean/fourcolor-classical/MettapediaFourColor'


def general_faces(rotation):
    seen, faces = set(), []
    for v, row in rotation.items():
        for w in row:
            if (v, w) in seen:
                continue
            root, d, cycle = (v, w), (v, w), []
            while d not in seen:
                seen.add(d)
                cycle.append(d)
                a, b = d
                neighbours = rotation[b]
                d = (b, neighbours[(neighbours.index(a)+1) % len(neighbours)])
            assert d == root
            faces.append(cycle)
    return faces


def geometry(rings=1):
    assert rings >= 1
    cases = json.loads((HERE / 'stopped-row-command-inputs.json').read_text())['cases']
    case = next(c for c in cases if c['id'] == 'Residual228')
    original = {v: list(map(int, row.split(',')))
                for v, row in enumerate(case['source_rotation'].split(';'))}
    old_word = byte_word((MAIN / 'StoppedRowResidualGeometry.lean').read_text(), 'faceWord')
    old_labels = {(v,w): old_word[3*v+i] for v,row in original.items()
                  for i,w in enumerate(row)}
    # Preserve the checked source's face names, rather than a new enumeration.
    assert all(len({old_labels[d] for d in face}) == 1 for face in face_cycles(original))
    rotation, count, width = sewing(case, rings+1, 0)
    graph, _, labels = class_check(rotation)
    deleted = set(range(count, count+2*width))
    grown = max(nx.connected_components(graph.subgraph(set(graph)-deleted)), key=len)
    retained = sorted(set(original)-set(case['row']))
    source = (MAIN / 'StoppedCapDualData.lean').read_text()
    sides = byte_word(source, 'sideWord')
    assert {sides[retained[v]] for v in grown if v < count} == {2}
    face_map = {}
    for v in grown:
        if v >= count:
            continue
        old = retained[v]
        for i, w in enumerate(rotation[v]):
            before, after = old_labels[old, original[old][i]], labels[v, w]
            assert before not in face_map or face_map[before] == after
            face_map[before] = after
    order = byte_word(source, 'faceWord')[58:116]
    assert set(order) == set(face_map)
    dual = nx.Graph((labels[v, w], labels[w, v]) for v in grown for w in rotation[v])
    extra = sorted(set(dual)-set(face_map.values()))
    assert extra == list(range(116, 116+18*rings))
    points = [face_map[f] for f in order]+extra
    inverse = {v: i for i, v in enumerate(points)}
    cap = nx.relabel_nodes(dual, inverse)
    old_upper = byte_word(source, 'upperWord')[174:348]
    old_edges = {(v, w) for v in range(58) for w in old_upper[3*v:3*v+3] if w < 58}
    assert set(map(frozenset, cap.subgraph(range(58)).edges())) == set(map(frozenset, old_edges))
    cone = cap.copy()
    n = len(cap)
    boundary = {inverse[f] for v in grown for w in rotation[v] if w in deleted
                for f in (labels[v,w], labels[w,v])}
    assert len(boundary) == 18
    boundary_graph = cap.subgraph(boundary)
    assert nx.is_connected(boundary_graph) and all(d == 2 for _,d in boundary_graph.degree())
    rim = [min(boundary)]
    next_vertex = min(boundary_graph[rim[0]])
    while next_vertex != rim[0]:
        previous = rim[-1]
        rim.append(next_vertex)
        next_vertex = next(v for v in boundary_graph[next_vertex] if v != previous)
    assert len(rim) == 18
    cone.add_edges_from((n, v) for v in rim)
    ok, embedding = nx.check_planarity(cone)
    assert ok
    stars = {v: list(embedding.neighbors_cw_order(v)) for v in cone}
    if stars[n][(stars[n].index(rim[0])+1) % 18] != rim[1]:
        stars = {v: list(reversed(row)) for v, row in stars.items()}
    start = stars[n].index(rim[0])
    stars[n] = stars[n][start:]+stars[n][:start]
    assert stars[n] == rim
    assert all(len(f) == 3 for f in general_faces(stars))
    assert len(cone) == n+1 and cone.number_of_edges() == 3*(n+1)-6
    if rings != 1:
        return dict(cap=cap, stars=stars, points=points, rim=rim)
    # Four local choices, followed by one frame joining their two classes.
    pairs = [(116, 12), (5, 118), (117, 13), (12, 119), (118, 68)]
    pairs = [tuple(inverse[v] for v in p) for p in pairs]
    joins = [(0, 4), (1, 4), (2, 4), (3, 1)]
    folds = [quotient_chart(cap, [pair]) for pair in pairs]
    joint = [quotient_chart(cap, [pairs[a], pairs[b]]) for a, b in joins]
    return dict(cap=cap, stars=stars, points=points, inner=[inverse[v] for v in (5,12,13)],
                pairs=pairs, joins=joins, folds=folds, joint=joint)


def quotient_chart(graph, pairs):
    classes = nx.utils.UnionFind(graph)
    for a, b in pairs:
        assert not graph.has_edge(a, b)
        classes.union(a, b)
    groups = list(classes.to_sets())
    root = {v: min(s) for s in groups for v in s}
    assert all(root[u] != root[v] for u, v in graph.edges())
    quotient = nx.Graph()
    quotient.add_nodes_from(root.values())
    quotient.add_edges_from((root[u], root[v]) for u, v in graph.edges())
    work, order = quotient.copy(), []
    while work:
        low = [v for v in work if work.degree(v) < 4]
        assert low, 'The identification does not have the required order.'
        v = min(low, key=lambda u: (work.degree(u), u))
        order.append(v)
        work.remove_node(v)
    index = {v: i for i, v in enumerate(order)}
    project = [index[root[v]] for v in range(len(graph))]
    upper, wx, wy = [], [], []
    for i, v in enumerate(order):
        later = sorted(index[w] for w in quotient[v] if index[w] > i)
        assert len(later) <= 3
        for j in later:
            x, y = next((x, y) for a, b in graph.edges() for x, y in ((a,b),(b,a))
                        if project[x] == i and project[y] == j)
            upper.append(j)
            wx.append(x)
            wy.append(y)
        for _ in range(3-len(later)):
            upper.append(255)
            wx.append(255)
            wy.append(255)
    return dict(project=project, representatives=order, upper=upper, wx=wx, wy=wy)


def emit(g):
    text = '''import MettapediaFourColor.AnnularFoldGeometry
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.GraphRotationRows
import Mettapedia.GraphTheory.FourColor.StoppedCapDuals

/-! # Spherical geometry of the first grown stopping cap

The original fifty-eight cap face vertices retain all original adjacencies.
Eighteen new annular vertices form its outer rim. A coned rim supplies the
spherical collar used by the structural identification selector. The charts
describe geometry, not colouring witnesses or successful histories.
-/

namespace FourColor.GrownCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
open Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

'''
    lengths = [len(g['stars'][v]) for v in range(77)]
    star_bytes = [x for v in range(77) for x in g['stars'][v]+[255]*(18-lengths[v])]
    cap_rows = [[w for w in g['stars'][v] if w != 76] for v in range(76)]
    text += paged_table('degreeWord', u16(lengths))+paged_table('starWord', u16(star_bytes))
    text += paged_table('capDegreeWord', u16(map(len, cap_rows)))
    text += paged_table('capStarWord', u16(x for row in cap_rows for x in row+[255]*(6-len(row))))
    text += '''def star (v : Fin 77) : List (Fin 77) :=
  (List.range (degreeWord.read v.val)).map fun i =>
    Fin.ofNat 77 (starWord.read (18*v.val+i))

theorem row_nodup : ∀ v, (star v).Nodup := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem row_local : ∀ v, (star v).all (fun w => decide
    (v ∈ star w ∧ w ≠ v)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

def ambient : SimpleGraph (Fin 77) where
  Adj u v := v ∈ star u
  symm := ⟨fun _ _ h => (of_decide_eq_true (List.all_eq_true.mp (row_local _) _ h)).1⟩
  loopless := ⟨fun v h => (of_decide_eq_true (List.all_eq_true.mp (row_local v) v h)).2 rfl⟩
instance : DecidableRel ambient.Adj := by unfold ambient; infer_instance

def rows : GraphRotationRows.Rows ambient := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(76,58),by decide +kernel⟩ : ambient.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 77 × Fin 77) := (p.2,rows.next p.2 p.1)
theorem faces_checked : ∀ u, (star u).all (fun v => decide
    (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (faces_checked d.fst) d.snd d.adj)

'''
    tour = []
    def visit(v, parent):
        tour.append(v)
        for w in tree[v]:
            if w != parent:
                visit(w, v)
                tour.append(v)
    tree = nx.dfs_tree(nx.Graph((v,w) for v,row in g['stars'].items() for w in row), 76).to_undirected()
    visit(76, None)
    text += 'def tour : List (Fin 77) := ['+','.join(map(str,tour))+']\n'
    text += '''theorem tour_chain : tour.IsChain ambient.Adj := by decide +kernel
theorem tour_covers : ∀ v : Fin 77, v ∈ tour := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem connected : ambient.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) tour_chain
  have reach (v : Fin 77) : ambient.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem dart_count : Nat.card ambient.Dart = 450 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])

def capStar (v : Fin 76) : List (Fin 76) :=
  (List.range (capDegreeWord.read v.val)).map fun i =>
    Fin.ofNat 76 (capStarWord.read (6*v.val+i))
theorem cap_local : ∀ v, (capStar v).all (fun w => decide
    (v ∈ capStar w ∧ w ≠ v)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def cap : SimpleGraph (Fin 76) where
  Adj u v := v ∈ capStar u
  symm := ⟨fun _ _ h => (of_decide_eq_true (List.all_eq_true.mp (cap_local _) _ h)).1⟩
  loopless := ⟨fun v h => (of_decide_eq_true (List.all_eq_true.mp (cap_local v) v h)).2 rfl⟩
instance : DecidableRel cap.Adj := by unfold cap; infer_instance

theorem old_upper_checked : ∀ p : Fin 58 × Fin 3,
    StoppedCapDuals.upper 1 p.1 p.2 < 58 →
      cap.Adj (p.1.castLE (by decide))
        (Fin.ofNat 76 (StoppedCapDuals.upper 1 p.1 p.2)) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem old_rows_checked : ∀ u : Fin 58,
    (capStar (u.castLE (by decide))).all (fun w => decide
      (w.val < 58 → (StoppedCapDuals.graph 1).Adj u (Fin.ofNat 58 w.val))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- Sparse edge checks prove the exact old induced graph, avoiding a
quadratic adjacency decision while retaining both directions. -/
theorem old_edges (u v : Fin 58) :
    (StoppedCapDuals.graph 1).Adj u v ↔
      cap.Adj (u.castLE (by decide)) (v.castLE (by decide)) := by
  constructor
  · intro edge
    obtain ⟨j,hj⟩ := edge.2
    rcases hj with hj | hj
    · have read := old_upper_checked (u,j) (by rw [hj]; exact v.isLt)
      have equal : Fin.ofNat 76 (StoppedCapDuals.upper 1 u j) = v.castLE (by decide) := by
        apply Fin.ext
        change StoppedCapDuals.upper 1 u j % 76 = v.val
        rw [hj,Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 58 < 76))]
      rwa [equal] at read
    · have read := old_upper_checked (v,j) (by rw [hj]; exact u.isLt)
      have equal : Fin.ofNat 76 (StoppedCapDuals.upper 1 v j) = u.castLE (by decide) := by
        apply Fin.ext
        change StoppedCapDuals.upper 1 v j % 76 = u.val
        rw [hj,Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide : 58 < 76))]
      rw [equal] at read
      exact read.symm
  · intro edge
    have read := of_decide_eq_true
      (List.all_eq_true.mp (old_rows_checked u) (v.castLE (by decide)) edge)
    have equal : Fin.ofNat 58 ((v.castLE (by decide : 58 ≤ 76)).val) = v := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt v.isLt
    simpa only [equal] using read v.isLt

theorem read_edges : ∀ u, (capStar u).all (fun v => decide
    (ambient.Adj u.castSucc v.castSucc)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def read : cap →g ambient where
  toFun := Fin.castSucc
  map_rel' := fun h => of_decide_eq_true (List.all_eq_true.mp (read_edges _) _ h)
def port (i : Fin 4) : Fin 76 := Fin.ofNat 76 (58+i.val)
theorem turns : ∀ i j : Fin 4, i.val+1 = j.val →
    faceStep ((port i).castSucc,76) = (76,(port j).castSucc) := by decide +kernel
def collar : FacialComponentBoundary.Collar cap rotation 4 where
  centre := 76
  read := read
  read_injective := Fin.castSucc_injective 76
  outside := by
    intro v same
    exact (Nat.ne_of_lt v.isLt) (congrArg Fin.val same)
  port := port
  port_injective := by decide +kernel
  edge := by decide +kernel
  turn := by
    intro i j h
    apply Dart.ext
    exact turns i j h

'''
    inner = ','.join(map(str,g['inner']))
    text += f'def inner : Fin 3 → Fin 76 := ![{inner}]\n'
    text += '''def cells : Cells cap where
  outer := port
  inner := inner
  rim := by decide +kernel
  spokes := by decide +kernel
  inner_edges := by decide +kernel

/-- The grown face graph really defeats the earlier three-neighbour order. -/
theorem minimum_four : ∀ v : Fin 76, 4 ≤ (capStar v).length := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- Every input colouring admits a useful neighbour identification after
at most one actual component switch. No input pattern is assumed. -/
theorem every_input_selects {α : Type*} [Fintype α] [DecidableEq α]
    (small : Fintype.card α ≤ 4) (C : cap.Coloring α) :
    ∃ D : cap.Coloring α, ∃ h : History C D, h.length ≤ 1 ∧ cells.Foldable D :=
  AnnularFoldGeometry.select collar cells (fun _ => rfl)
    cyclic connected planar small C

end FourColor.GrownCapGeometry
'''
    return text


def emit_folds(g):
    text = '''import MettapediaFourColor.GrownCapGeometry
import Mettapedia.GraphTheory.Kempe.Identification
import Mettapedia.GraphTheory.Kempe.OrderedColouring

/-! # Exact identification charts for the grown cap

Five single identifications and four overlaps retain complete original edge
witnesses. Elimination orders construct proper colourings and connect their
joint-compatible inputs. The data contain no colouring or recolouring table.
-/

namespace FourColor.GrownCapFolds

open SimpleGraph Mettapedia.GraphTheory.FourColor
open Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
open Mettapedia.GraphTheory.Kempe.OrderedElimination
open Mettapedia.GraphTheory.Kempe.Identification
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open GrownCapGeometry

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

'''
    for name, values in (
        ('pairWord', [v for pair in g['pairs'] for v in pair]),
        ('joinWord', [v for pair in g['joins'] for v in pair]),
        ('upperWord', [v for q in g['folds'] for v in q['upper']]),
        ('projectWord', [v for q in g['folds'] for v in q['project']]),
        ('representativeWord', [v for q in g['folds'] for v in q['representatives']]),
        ('witnessXWord', [v for q in g['folds'] for v in q['wx']]),
        ('witnessYWord', [v for q in g['folds'] for v in q['wy']]),
        ('jointUpperWord', [v for q in g['joint'] for v in q['upper']]),
        ('jointProjectWord', [v for q in g['joint'] for v in q['project']]),
    ):
        text += paged_table(name, u16(values))
    text += '''def left (f : Fin 5) : Fin 76 := Fin.ofNat 76 (pairWord.read (2*f.val))
def right (f : Fin 5) : Fin 76 := Fin.ofNat 76 (pairWord.read (2*f.val+1))
def joinLeft (j : Fin 4) : Fin 5 := Fin.ofNat 5 (joinWord.read (2*j.val))
def joinRight (j : Fin 4) : Fin 5 := Fin.ofNat 5 (joinWord.read (2*j.val+1))
def upper (f : Fin 5) (v : Fin 75) (s : Fin 3) : Nat :=
  upperWord.read (225*f.val+3*v.val+s.val)
def folded (f : Fin 5) := forwardGraph (upper f)
instance (f : Fin 5) : DecidableRel (folded f).Adj :=
  inferInstanceAs (DecidableRel (forwardGraph (upper f)).Adj)
def project (f : Fin 5) (v : Fin 76) : Fin 75 :=
  Fin.ofNat 75 (projectWord.read (76*f.val+v.val))
def representative (f : Fin 5) (v : Fin 75) : Fin 76 :=
  Fin.ofNat 76 (representativeWord.read (75*f.val+v.val))
def witnessX (f : Fin 5) (v : Fin 75) (s : Fin 3) : Fin 76 :=
  Fin.ofNat 76 (witnessXWord.read (225*f.val+3*v.val+s.val))
def witnessY (f : Fin 5) (v : Fin 75) (s : Fin 3) : Fin 76 :=
  Fin.ofNat 76 (witnessYWord.read (225*f.val+3*v.val+s.val))

theorem higher_checked : ∀ p : Fin 5 × (Fin 75 × Fin 3),
    upper p.1 p.2.1 p.2.2 < 75 → p.2.1.val < upper p.1 p.2.1 p.2.2 := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem project_edges : ∀ p : Fin 5 × Fin 76,
    (capStar p.2).all (fun w => decide
      ((folded p.1).Adj (project p.1 p.2) (project p.1 w))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def projection (f : Fin 5) : cap →g folded f where
  toFun := project f
  map_rel' := fun {u v} h => of_decide_eq_true
    (List.all_eq_true.mp (project_edges (f,u)) v h)
theorem inverse_checked : ∀ p : Fin 5 × Fin 75,
    project p.1 (representative p.1 p.2) = p.2 := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem witnesses_checked : ∀ p : Fin 5 × (Fin 75 × Fin 3),
    upper p.1 p.2.1 p.2.2 < 75 →
      cap.Adj (witnessX p.1 p.2.1 p.2.2) (witnessY p.1 p.2.1 p.2.2) ∧
      project p.1 (witnessX p.1 p.2.1 p.2.2) = p.2.1 ∧
      project p.1 (witnessY p.1 p.2.1 p.2.2) =
        Fin.ofNat 75 (upper p.1 p.2.1 p.2.2) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

theorem edge_witness (f : Fin 5) (u v : Fin 75) (h : (folded f).Adj u v) :
    ∃ x y, cap.Adj x y ∧ project f x = u ∧ project f y = v := by
  obtain ⟨s,hs⟩ := h.2
  rcases hs with hs | hs
  · obtain ⟨edge,hx,hy⟩ := witnesses_checked (f,(u,s)) (hs ▸ v.isLt)
    have same : Fin.ofNat 75 (upper f u s) = v := by
      apply Fin.ext
      change upper f u s % 75 = v.val
      rw [hs,Nat.mod_eq_of_lt v.isLt]
    exact ⟨_,_,edge,hx,hy.trans same⟩
  · obtain ⟨edge,hx,hy⟩ := witnesses_checked (f,(v,s)) (hs ▸ u.isLt)
    have same : Fin.ofNat 75 (upper f v s) = u := by
      apply Fin.ext
      change upper f v s % 75 = u.val
      rw [hs,Nat.mod_eq_of_lt u.isLt]
    exact ⟨_,_,edge.symm,hy.trans same,hx⟩

def quotient (f : Fin 5) : QuotientData cap (folded f) where
  project := projection f
  representative := representative f
  right_inverse := fun v => inverse_checked (f,v)
  edge_witness := edge_witness f

theorem fibres_checked : ∀ p : Fin 5 × Fin 76,
    representative p.1 (project p.1 p.2) = p.2 ∨
      (representative p.1 (project p.1 p.2) = left p.1 ∧ p.2 = right p.1) ∨
      (representative p.1 (project p.1 p.2) = right p.1 ∧ p.2 = left p.1) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem pair_checked : ∀ f : Fin 5, project f (left f) = project f (right f) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- The only joint compatibility condition is the identified pair's actual
colour equality. All other original vertices retain their own value. -/
theorem compatible {α : Type*} (f : Fin 5) (C : cap.Coloring α)
    (same : C (left f) = C (right f)) : (quotient f).Compatible C := by
  have retained (v : Fin 76) : C (representative f (project f v)) = C v := by
    rcases fibres_checked (f,v) with h | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact congrArg C h
    · exact (congrArg C hx).trans (same.trans (congrArg C hy).symm)
    · exact (congrArg C hx).trans (same.symm.trans (congrArg C hy).symm)
  intro u v h
  change project f u = project f v at h
  exact (retained u).symm.trans ((congrArg (fun x => C (representative f x)) h).trans (retained v))

theorem frame_connected (f : Fin 5) (C D : cap.Coloring Color)
    (hC : C (left f) = C (right f)) (hD : D (left f) = D (right f)) :
    D ∈ cap.KempeClosure C :=
  (quotient f).connected_fibre
    (fun X Y => forward_connected (upper f)
      (fun v s => higher_checked (f,(v,s))) (by decide +kernel) X Y)
    C D (compatible f C hC) (compatible f D hD)

def jointUpper (j : Fin 4) (v : Fin 74) (s : Fin 3) : Nat :=
  jointUpperWord.read (222*j.val+3*v.val+s.val)
def jointGraph (j : Fin 4) := forwardGraph (jointUpper j)
instance (j : Fin 4) : DecidableRel (jointGraph j).Adj :=
  inferInstanceAs (DecidableRel (forwardGraph (jointUpper j)).Adj)
def jointProject (j : Fin 4) (v : Fin 76) : Fin 74 :=
  Fin.ofNat 74 (jointProjectWord.read (76*j.val+v.val))
theorem joint_higher : ∀ p : Fin 4 × (Fin 74 × Fin 3),
    jointUpper p.1 p.2.1 p.2.2 < 74 →
      p.2.1.val < jointUpper p.1 p.2.1 p.2.2 := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem joint_edges : ∀ p : Fin 4 × Fin 76,
    (capStar p.2).all (fun w => decide
      ((jointGraph p.1).Adj (jointProject p.1 p.2) (jointProject p.1 w))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def jointProjection (j : Fin 4) : cap →g jointGraph j where
  toFun := jointProject j
  map_rel' := fun {u v} h => of_decide_eq_true
    (List.all_eq_true.mp (joint_edges (j,u)) v h)
theorem joint_pairs : ∀ j : Fin 4,
    jointProject j (left (joinLeft j)) = jointProject j (right (joinLeft j)) ∧
    jointProject j (left (joinRight j)) = jointProject j (right (joinRight j)) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- One greedy witness on a simultaneous identification supplies both
frame equalities on the same genuine original colouring. -/
theorem joint_witness (j : Fin 4) :
    ∃ C : cap.Coloring Color,
      C (left (joinLeft j)) = C (right (joinLeft j)) ∧
      C (left (joinRight j)) = C (right (joinRight j)) := by
  obtain ⟨D⟩ := forward_colourable (α := Color) (jointUpper j)
    (fun v s => joint_higher (j,(v,s))) (by decide +kernel)
  exact ⟨D.comp (jointProjection j),
    congrArg D (joint_pairs j).1,congrArg D (joint_pairs j).2⟩

/-- A native original witness is constructed from the fifth frame's order.
No source colouring or complete Four Colour theorem is assumed. -/
theorem native_witness :
    ∃ C : cap.Coloring Color, C (left 4) = C (right 4) := by
  obtain ⟨D⟩ := forward_colourable (α := Color) (upper 4)
    (fun v s => higher_checked (4,(v,s))) (by decide +kernel)
  exact ⟨D.comp (projection 4),congrArg D (pair_checked 4)⟩

end FourColor.GrownCapFolds
'''
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    g = geometry()
    full = emit(g)
    split = full.index('def collar :')
    rows = full[:split]+'\nend FourColor.GrownCapGeometry\n'
    geometry_consumer = '''import MettapediaFourColor.GrownCapRows

/-! The exact coned rows supply the planar collar for every input colouring.
The symbolic consumer introduces no further geometry or colouring table. -/

namespace FourColor.GrownCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

'''+full[split:]
    full_folds = emit_folds(g)
    compatibility_start = full_folds.index('/-- The only joint compatibility')
    joint_start = full_folds.index('def jointUpper (')
    witnesses_start = full_folds.index('/-- One greedy witness')
    folds_data = (full_folds[:compatibility_start]+
                  full_folds[joint_start:witnesses_start]+
                  '\nend FourColor.GrownCapFolds\n')
    folds_consumer = '''import MettapediaFourColor.GrownCapFoldData

/-! Exact pair and overlap charts supply structural colouring histories
and native witnesses without further finite checks of colouring inputs. -/

namespace FourColor.GrownCapFolds

open SimpleGraph Mettapedia.GraphTheory.FourColor
open Mettapedia.GraphTheory.Kempe.OrderedElimination
open Mettapedia.GraphTheory.Kempe.Identification
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open GrownCapGeometry

'''+full_folds[compatibility_start:joint_start]+full_folds[witnesses_start:]
    outputs = {CLASSICAL/'GrownCapRows.lean': rows,
               CLASSICAL/'GrownCapGeometry.lean': geometry_consumer,
               CLASSICAL/'GrownCapFoldData.lean': folds_data,
               CLASSICAL/'GrownCapFolds.lean': folds_consumer}
    for path, text in outputs.items():
        if args.check:
            assert path.read_text() == text, f'{path.name} differs from its generator'
        else:
            if not path.exists() or path.read_text() != text:
                path.write_text(text)
    print(json.dumps({'cap_vertices':len(g['cap']), 'cap_edges':g['cap'].number_of_edges(),
                      'selected_folds':len(g['folds']), 'joint_folds':len(g['joint']),
                      'new_colour_table_bytes':0}))


if __name__ == '__main__':
    main()
