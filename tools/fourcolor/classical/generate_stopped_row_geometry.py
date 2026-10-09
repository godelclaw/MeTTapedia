#!/usr/bin/env python3
"""Emit and replay face and parent charts for the literal residual deletion.

The emitter supplies small untrusted geometry charts. Lean checks the actual
facial permutation and parent edges before deriving connected, bridgeless,
spherical cubic geometry and the five-or-six face condition. No colouring
input or recolouring search is used.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

import networkx as nx

from alternating_lobe_probe import data
from generate_dual_truncate_certificates import byte_table, decoded_table, paged_table, rotation_tables, u16
from stopped_row_repair_probe import small_map

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def geometry(rotation):
    tables = rotation_tables(rotation)
    n = tables['vertices']
    mates = [tables['mates'][2*i] + 256*tables['mates'][2*i+1] for i in range(3*n)]
    rho = lambda d: 3*(d//3) + (d%3+1)%3
    phi = lambda d: rho(mates[d])
    labels = [-1]*(3*n)
    representatives = []
    faces = []
    for root in range(3*n):
        if labels[root] >= 0:
            continue
        f = len(faces)
        d = root
        walk = []
        while labels[d] < 0:
            labels[d] = f
            walk.append(d)
            d = phi(d)
        assert d == root
        representatives.append(root)
        faces.append(walk)
    rows = tables['rows']
    graph = nx.Graph((v, w) for v, row in enumerate(rows) for w in row)
    assert nx.is_connected(graph) and not list(nx.bridges(graph))
    assert n - tables['edges'] + len(faces) == 2
    assert all(len(face) in (5, 6) for face in faces)
    assert all(labels[d] != labels[mates[d]] for d in range(3*n))
    distance = dict(nx.single_source_shortest_path_length(graph, 0))
    ranks = [distance[v] for v in range(n)]
    parents = [0 if v == 0 else next(i for i, w in enumerate(rows[v])
                                    if distance[w] < distance[v]) for v in range(n)]
    assert max(ranks) < 256 and len(faces) < 256
    return dict(tables=tables, labels=labels, representatives=representatives,
                ranks=ranks, parents=parents, face_lengths=[len(f) for f in faces])


def emit_part(namespace, code_name, valid_name, g):
    n, m = g['tables']['vertices'], g['tables']['edges']
    f = len(g['representatives'])
    text = f'namespace {namespace}\n\nabbrev code := {code_name}\nabbrev valid := {valid_name}\nabbrev RS := code.rotation valid\n\n'
    text += byte_table('faceWord', g['labels'])
    text += paged_table('representatives', u16(g['representatives']))
    text += byte_table('rankWord', g['ranks'])
    text += byte_table('parentSlotWord', g['parents'])
    text += f'''def faceLabel (d : RS.D) : Fin {f} :=
  Fin.ofNat {f} ((faceWord.get! (index d)).toNat)

def faceRepresentative (f : Fin {f}) : RS.D :=
  position {n} (representatives.read f.val)

theorem faces_checked :
    (∀ d, faceLabel (RS.phi d) = faceLabel d) ∧
      (∀ f, faceLabel (faceRepresentative f) = f) ∧
      (∀ d, ∃ n : Fin 6, (RS.phi ^ n.val) d = faceRepresentative (faceLabel d)) ∧
      (∀ d, faceLabel d ≠ faceLabel (RS.alpha d)) := by
  decide +kernel

def reading : FaceReading RS {f} where
  label := faceLabel
  representative := faceRepresentative
  invariant := faces_checked.1
  represented := faces_checked.2.1
  inOrbit d := by
    obtain ⟨n, hn⟩ := faces_checked.2.2.1 d
    exact ⟨(n.val : Int), by simpa only [zpow_natCast] using hn⟩
  separated := faces_checked.2.2.2

def parentSlot (v : Fin {n}) : Fin 3 :=
  Fin.ofNat 3 ((parentSlotWord.get! v.val).toNat)

def rank (v : Fin {n}) : Nat := (rankWord.get! v.val).toNat

theorem parent_checked : ∀ v : Fin {n}, v ≠ 0 →
    rank (RS.vertOf (RS.alpha (v, parentSlot v))) < rank v := by
  decide +kernel

theorem connected : (rotationPrimalGraph RS).Connected :=
  connected_of_rank RS 0 (fun v => (v, parentSlot v)) (fun _ => rfl) rank parent_checked

theorem face_count : Fintype.card (OrbitFace RS) = {f} := reading.face_count

theorem euler :
    (Fintype.card (Fin {n}) : Int) - Fintype.card (Fin {m}) +
      Fintype.card (OrbitFace RS) = 2 := by
  rw [face_count]
  norm_num

theorem map_class : BridgelessSphericalCubicMapData RS := {{
  spherical := {{ cubic := code.cubic valid, euler := euler }}
  primalConnected := connected
  vertexRotationCyclic := code_rotationCyclic code valid
  edgeBridgeFree := reading.bridgeFree }}

theorem face_sizes_checked : ∀ f : Fin {f},
    (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 6 := by
  decide +kernel

theorem fullerene : OrbitFaceFullerene RS := reading.fullerene face_sizes_checked

end {namespace}

'''
    return text


def emit():
    case = next(c for c in json.loads((HERE/'stopped-row-command-inputs.json').read_text())['cases']
                if c['id'] == 'Residual228')
    assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
    source = geometry(case['source_rotation'])
    graph, alpha, rho, faces = data(case['source_rotation'])
    row, cut = case['row'], set(case['row'])
    small, left, right, cyclic, checks = small_map(graph, rho, row, case['shift'])
    vertices = sorted(set(graph)-cut)
    index_of = {v: i for i, v in enumerate(vertices)}
    redirect = {}
    for i in range(len(left)):
        j = (i+case['shift']) % len(left)
        redirect[left[i], row[2*i]] = right[j]
        redirect[right[j], row[2*j+1]] = left[i]
    rows = [[index_of[redirect.get((v,w),w)] for w in source['tables']['rows'][v]]
            for v in vertices]
    smaller = geometry(';'.join(','.join(map(str,row)) for row in rows))
    for module, prefix, charts in [('DualTruncateResidualCertificate2','target',source),
                                    ('StoppedRowResidualRepair','small',smaller)]:
        text = (LEAN/(module+'.lean')).read_text()
        for role, name in [('neighbours','Neighbours'),('incidence','Incidence'),
                           ('mates','Mates'),('representatives','Representatives')]:
            values = charts['tables'][role]
            assert decoded_table(text,prefix+name) == [values[i]+256*values[i+1] for i in range(0,len(values),2)]
    text = '''import Mettapedia.GraphTheory.FourColor.CubicRotationGeometryLabels
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualRepair

/-! # Geometry of the literal large stopping-map deletion

The actual source and replacement retain their prescribed cyclic orders.
Compact face and parent charts establish connected, bridgeless, spherical
cubic geometry and five-or-six facial boundaries for both maps. This closes
the induction-class obligation for the literal operation, independently of
its supplied repair history. Universal repair is not asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry

open CubicRotationByteCertificate CubicRotationGeometryLabels
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceOrbitPartitionBridge GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TwoEdgeCutMinimality StoppedRowCommandCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

'''
    base = 'StoppedRowCommandConsumers.Residual228.'
    text += emit_part('Source',base+'source',base+'source_valid',source)
    text += emit_part('Smaller',base+'small',base+'small_valid',smaller)
    text += '''/-- The same literal operation and original incidences now have proved
induction geometry on both sides. No colouring or useful repair is assumed. -/
theorem literal_class_preservation :
    LiteralDeletion StoppedRowCommandConsumers.Residual228.source
      StoppedRowCommandConsumers.Residual228.small
      StoppedRowCommandConsumers.Residual228.keep 18
      StoppedRowCommandConsumers.Residual228.chart
      StoppedRowCommandConsumers.Residual228.embedding
      StoppedRowCommandConsumers.Residual228.row
      StoppedRowCommandConsumers.Residual228.ports ∧
    BridgelessSphericalCubicMapData Source.RS ∧
    BridgelessSphericalCubicMapData Smaller.RS ∧
    OrbitFaceFullerene Source.RS ∧ OrbitFaceFullerene Smaller.RS ∧
    Fintype.card (Fin 192) < Fintype.card (Fin 228) :=
  ⟨StoppedRowCommandConsumers.Residual228.literal_deletion,
    Source.map_class, Smaller.map_class, Source.fullerene, Smaller.fullerene,
    StoppedRowCommandConsumers.Residual228.strict_decrease⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry
'''
    payload = sum(len(g['labels'])+2*len(g['representatives'])+len(g['ranks'])+len(g['parents'])
                  for g in [source,smaller])
    receipt = dict(classification='INDEPENDENT_LITERAL_GEOMETRY_REPLAY',
                   source_rotation_sha256=case['source_rotation_sha256'],
                   source_vertices=source['tables']['vertices'],smaller_vertices=smaller['tables']['vertices'],
                   source_faces=len(source['representatives']),smaller_faces=len(smaller['representatives']),
                   source_face_lengths=dict(collections.Counter(source['face_lengths'])),
                   smaller_face_lengths=dict(collections.Counter(smaller['face_lengths'])),
                   deleted_vertices=len(row),geometry_chart_bytes=payload,new_colouring_table_bytes=0,
                   complete_adjacency_cyclic_order_and_edge_tables_matched=True,
                   scope='Actual finite source and replacement geometry only; no universal repair or unbounded occurrence supply.')
    return text,receipt


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output-directory',type=Path)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--receipt',type=Path)
    args=parser.parse_args()
    text,receipt=emit()
    if args.check:
        assert text == (LEAN/'StoppedRowResidualGeometry.lean').read_text()
    if args.output_directory:
        args.output_directory.mkdir(parents=True,exist_ok=True)
        (args.output_directory/'StoppedRowResidualGeometry.lean').write_text(text)
    if args.receipt:
        args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
