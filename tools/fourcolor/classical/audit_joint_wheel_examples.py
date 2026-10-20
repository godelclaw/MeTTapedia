"""Build two spherical joint-wheel consumers and their complete witnesses.

The graph geometry is two matched-wheel disks joined by a triangulated
annulus. Program checks are exploration evidence; the emitted Lean files
check their incidences, rotations, sphere counts and complete colourings.
"""

from collections import Counter, deque
from pathlib import Path
import argparse
import json

import networkx as nx

from audit_even_wheel_repair import geometry, cycle_lists
from audit_capped_triangle_strip import from_faces

ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean/fourcolor-classical/MettapediaFourColor"


def sphere(n, pairs):
    a, ka, pa, ha, ta = geometry(n, pairs)
    b, kb, pb, hb, tb = geometry(n, pairs)
    offset = len(a["adjacency"])
    move = lambda v: v + offset
    faces = a["faces"][:-1] + [[move(v) for v in f] for f in b["faces"][:-1]]
    middle = list(range(offset + len(b["adjacency"]),
                        offset + len(b["adjacency"]) + len(a["ring"])))
    rows = [a["ring"], middle, [move(v) for v in reversed(b["ring"])]]
    for left, right in zip(rows, rows[1:]):
        for i in range(len(left)):
            j = (i + 1) % len(left)
            faces += [[left[j], left[i], right[i]], [left[j], right[i], right[j]]]
    graph = from_faces(faces, faces[-1][::-1])
    patches = []
    for cluster, petals, hats, free in [(ka, pa, ha, ta),
        ({move(v) for v in kb}, [move(v) for v in pb],
         {i: move(v) for i, v in hb.items()}, {i: move(v) for i, v in tb.items()})]:
        hub = next(v for v in cluster if v not in petals and v not in hats.values())
        old_free = {v: free[i] for i, v in enumerate(petals)}
        ordered = graph["stars"][hub]
        patches.append(dict(hub=hub, petals=ordered, hats=sorted(hats.values()),
                            free=[old_free[v] for v in ordered], cluster=set(cluster)))
    return graph, patches


def parents(adjacency, root, allowed=None):
    allowed = set(adjacency) if allowed is None else set(allowed)
    parent, rank, queue = {root: root}, {root: 0}, deque([root])
    while queue:
        v = queue.popleft()
        for w in sorted(adjacency[v] & allowed):
            if w not in rank:
                parent[w], rank[w] = v, rank[v] + 1
                queue.append(w)
    assert set(parent) == allowed
    return ([parent.get(v, root) for v in range(len(adjacency))],
            [rank.get(v, 0) for v in range(len(adjacency))])


def colouring(adjacency, fixed):
    calls = 0

    def extend(values):
        nonlocal calls
        calls += 1
        if calls > 100000:
            raise RuntimeError("Bounded example-colouring search exhausted")
        if len(values) == len(adjacency):
            return values
        domains = {v: set(range(4)) - {values[w] for w in adjacency[v] if w in values}
                   for v in adjacency if v not in values}
        v = min(domains, key=lambda v: (len(domains[v]), -len(adjacency[v]), v))
        for c in sorted(domains[v]):
            answer = extend(values | {v: c})
            if answer is not None:
                return answer
        return None

    result = extend(fixed)
    assert result is not None
    assert all(result[v] != result[w] for v in adjacency for w in adjacency[v])
    return result, calls


def example(n, pairs, different):
    graph, patches = sphere(n, pairs)
    adj = graph["adjacency"]
    assert set(adj) == set(range(len(adj)))
    supports = [p["cluster"] | set(p["free"]) for p in patches]
    assert supports[0].isdisjoint(supports[1])
    assert not any(adj[v] & patches[1]["cluster"] for v in patches[0]["cluster"])
    owner = {v: -i - 1 for i, p in enumerate(patches) for v in p["cluster"]}
    q = lambda v: owner.get(v, v)
    reduced = {q(v): set() for v in adj}
    for v in adj:
        for w in adj[v]:
            if q(v) != q(w):
                reduced[q(v)].add(q(w))
    values, calls = colouring(reduced, {-1: 0, -2: int(different)})
    base = [values[q(v)] for v in range(len(adj))]
    full = list(base)
    for p in patches:
        colors, _ = cycle_lists(values[q(p["hub"])], [values[q(v)] for v in p["free"]])
        for v, c in zip(p["petals"], colors):
            full[v] = c
    assert all(full[v] != full[w] for v in adj for w in adj[v])
    assert nx.check_planarity(nx.Graph(adj))[0]
    assert nx.check_planarity(nx.Graph(reduced))[0]
    parent, rank = parents(adj, 0)
    _, level = parents(adj, patches[0]["hub"])
    assert level[patches[1]["hub"]] == 6
    boundary_parent, boundary_rank = [], []
    for p in patches:
        boundary = set.union(*(adj[v] for v in p["cluster"])) - p["cluster"]
        pp, rr = parents(adj, p["free"][0], boundary)
        boundary_parent.append(pp)
        boundary_rank.append(rr)
    return dict(graph=graph, patches=patches, parent=parent, rank=rank, level=level,
                boundary_parent=boundary_parent, boundary_rank=boundary_rank,
                base=base, full=full, search_nodes=calls, smaller_vertices=len(reduced),
                darts=sum(map(len, adj.values())),
                retained_darts=sum(1 for v in adj for w in adj[v] if q(v) != q(w)))


def vec(values):
    values = list(map(str, values))
    if len(values) <= 12:
        return "![" + ", ".join(values) + "]"
    return "![\n    " + ",\n    ".join(
        ", ".join(values[i:i + 12]) for i in range(0, len(values), 12)) + "\n  ]"


def matrix(rows):
    return "![\n  " + ",\n  ".join(vec(row) for row in rows) + "]"


TEMPLATE = r'''import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.NearLinearDiamondData
import MettapediaFourColor.JointWheelCarrierRepair
import MettapediaFourColor.JointWheelPacking
import MettapediaFourColor.JointWheelLevelSeparation

/-!
# @TITLE@

Two actual wheel disks are joined by a triangulated annulus. Complete
cyclic stars, connected open boundaries and a complete joint quotient
colouring are checked below. The general simultaneous operation provides
planarity and reconstruction; no complete Four Colour theorem is used.
-/

namespace FourColor.@NAME@

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin @SIZE@

def rowSource (v : V) : String :=
  match v.val with
@ROWS@
  | _ => ""

def rawRow (v : V) : List ℕ := (NearLinearDiamondData.rows (rowSource v)).headD []

theorem row_valid : ∀ v : V, (rawRow v).all (fun n => decide (n < @SIZE@)) = true := by
  decide +kernel

/-- Flat adjacency bytes per row; the textual decoding is
checked once, then all incidence proofs use the same decoded neighbours. -/
def encodedRow (v : V) : ByteArray :=
  match v.val with
@ADJ_BYTES@
  | _ => ByteArray.empty

def decodedRow (v : V) : List ℕ :=
  (encodedRow v).data.toList.map UInt8.toNat

theorem decoded_row (v : V) : decodedRow v = rawRow v := by
  fin_cases v <;> decide +kernel

def star (v : V) : List V := (decodedRow v).map fun n => ⟨n % @SIZE@, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0, @OUTER@), by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches
theorem triangular : Triangular rotation := by
  unfold Triangular
  decide +kernel

def parent : V → V := @PARENT@
def rank : V → ℕ := @RANK@
def level : V → ℕ := @LEVEL@

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = @DARTS@ := by
  have count : Fintype.card graph.Dart = ∑ v : V, graph.degree v := by
    exact graph.dart_card_eq_sum_degrees
  calc
    _ = ∑ v : V, graph.degree v := count
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def hub (i : Fin 2) : V := @HUBS@ i
def petals (i : Fin 2) : Fin @WIDTH@ → V := @PETALS@ i
def hatRow (i : Fin 2) : List V := @HATS@ i
def hats (i : Fin 2) : Set V := {v | v ∈ hatRow i}
instance (i : Fin 2) : DecidablePred (· ∈ hats i) := fun _ => inferInstanceAs (Decidable (_ ∈ hatRow i))
def free (i : Fin 2) : Fin @WIDTH@ → V := @FREE@ i

def occurrence (i : Fin 2) : MatchedWheelOccurrence.Data graph where
  n := @PARAMETER@
  even := by decide
  hub := hub i
  petal := petals i
  petal_injective := by fin_cases i <;> decide +kernel
  hub_ne_petal := by fin_cases i <;> decide +kernel
  hub_adj := by fin_cases i <;> decide +kernel
  rim_adj := by fin_cases i <;> decide +kernel
  hats := hats i
  hat_ne_hub := by fin_cases i <;> decide +kernel
  hat_ne_petal := by fin_cases i <;> decide +kernel
  independent := by fin_cases i <;> decide +kernel
  incident := by fin_cases i <;> decide +kernel
  free := free i
  free_ne_hub := by fin_cases i <;> decide +kernel
  free_ne_petal := by fin_cases i <;> decide +kernel
  free_not_hat := by fin_cases i <;> decide +kernel
  free_adj := by fin_cases i <;> decide +kernel
  attachments := by fin_cases i <;> decide +kernel

instance clusterDecidable (i : Fin 2) : DecidablePred (· ∈ (occurrence i).cluster) := by
  intro v
  change Decidable ((v = hub i ∨ ∃ j : Fin @WIDTH@, v = petals i j) ∨ v ∈ hats i)
  infer_instance

instance boundaryDecidable (i : Fin 2) :
    DecidablePred (· ∈ JointWheelExterior.boundary occurrence i) := by
  intro v
  change Decidable (v ∉ (occurrence i).cluster ∧
    ∃ u : V, u ∈ (occurrence i).cluster ∧ graph.Adj u v)
  infer_instance

theorem hub_order : ∀ (i : Fin 2) (j : Fin @WIDTH@),
    (rotation.vertexRotation
      (⟨(hub i, petals i j), ((occurrence i).hub_adj _).mpr ⟨j, rfl⟩⟩ : graph.Dart)).snd =
        petals i (j + 1) := by decide +kernel

theorem hub_degrees (i : Fin 2) : graph.degree (hub i) = @WIDTH@ := by
  rw [degree_length]
  fin_cases i <;> decide +kernel

theorem matched_degrees : @PROFILE@ := by
  simp_rw [degree_length]
  decide +kernel

theorem level_step : ∀ u v : V, graph.Adj u v → level v ≤ level u + 1 := by decide +kernel
theorem hub_levels : level (hub 0) = 0 ∧ level (hub 1) = 6 := by decide +kernel

theorem separated_guards : JointWheelQuotient.Separated occurrence ∧
    JointWheelExterior.NoCross occurrence :=
  JointWheelLevelSeparation.separated_guards occurrence level level_step (by decide +kernel)

def boundaryParent (i : Fin 2) : V → V := @BPARENT@ i
def boundaryRank (i : Fin 2) : V → ℕ := @BRANK@ i

theorem boundary_parents : ∀ (i : Fin 2) (v : V),
    v ∈ JointWheelExterior.boundary occurrence i →
      boundaryParent i v ∈ JointWheelExterior.boundary occurrence i ∧
        (v ≠ free i 0 → graph.Adj v (boundaryParent i v) ∧
          boundaryRank i (boundaryParent i v) < boundaryRank i v) := by decide +kernel

def boundaryRoot (i : Fin 2) : JointWheelExterior.boundary occurrence i :=
  ⟨free i 0, (occurrence i).free_not_cluster 0,
    petals i 0, (occurrence i).petal_mem_cluster 0, (occurrence i).free_adj 0⟩

theorem boundaries (i : Fin 2) :
    (graph.induce (JointWheelExterior.boundary occurrence i)).Connected := by
  let parent' (v : JointWheelExterior.boundary occurrence i) :=
    (⟨boundaryParent i v.val, (boundary_parents i v.val v.property).1⟩ :
      JointWheelExterior.boundary occurrence i)
  apply RankedGraphConnectivity.connected _ (boundaryRoot i) parent' (fun v => boundaryRank i v.val)
  intro v different
  exact (boundary_parents i v.val v.property).2
    (fun same => different (Subtype.ext same))

def baseColour : V → Color := @COLOURS@

theorem colour_constant : ∀ (i : Fin 2) (v : V), v ∈ (occurrence i).cluster →
    baseColour v = baseColour (hub i) := by decide +kernel

theorem coloured_edges : ∀ u v : V, graph.Adj u v → baseColour u ≠ baseColour v ∨
    ∃ i : Fin 2, u ∈ (occurrence i).cluster ∧ v ∈ (occurrence i).cluster := by decide +kernel

abbrev quotient := JointWheelQuotient.quotient occurrence separated_guards.1
abbrev carrier := QuotientDartGeometry.carrier rotation triangular quotient

noncomputable def colourValue : JointWheelQuotient.Vertex occurrence separated_guards.1 → Color :=
  Quotient.lift baseColour (by
    intro x y related
    rcases related with rfl | ⟨i, hx, hy⟩
    · rfl
    · exact (colour_constant i x hx).trans (colour_constant i y hy).symm)

noncomputable def colouring :
    (JointWheelQuotient.source occurrence separated_guards.1).Coloring Color :=
  SimpleGraph.Coloring.mk colourValue (by
    rintro a b ⟨different, x, y, edge, hx, hy⟩ same
    have equal : baseColour x = baseColour y := by
      change colourValue (quotient x) = colourValue (quotient y)
      change quotient x = a at hx
      change quotient y = b at hy
      rw [hx, hy]; exact same
    rcases coloured_edges x y edge with unequal | ⟨i, first, last⟩
    · exact unequal equal
    · exact different (hx.symm.trans
        (((JointWheelQuotient.quotient_eq occurrence separated_guards.1).mpr
          (Or.inr ⟨i, first, last⟩)).trans hy)))

noncomputable def dartColour
    (d : {d : graph.Dart // QuotientDartGeometry.keep quotient d}) : Color :=
  colouring (quotient d.val.fst)

theorem dart_colouring : carrier.GraphColoring dartColour := by
  constructor
  · intro d
    exact (colouring.valid (SimpleGraph.map_adj_apply' d.val.adj d.property)).symm
  · intro d
    exact congrArg colouring (QuotientDartGeometry.label_node rotation triangular quotient d)

theorem removed_darts : (∑ i : Fin 2, Nat.card (graph.induce (occurrence i).cluster).Dart) =
    @REMOVED@ := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem cluster_vertices : (∑ i : Fin 2, Nat.card (occurrence i).cluster) = @CLUSTER@ := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem quotient_vertices : Nat.card (JointWheelQuotient.Vertex occurrence separated_guards.1) =
    @QUOTIENT@ := by
  have partition := JointWheelRegionCounts.vertex_count occurrence separated_guards.1
  have original_count : Nat.card V = @SIZE@ := by simp only [V, Nat.card_fin]
  rw [cluster_vertices, original_count] at partition
  norm_num at partition
  omega

theorem retained_darts : Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} =
    @RETAINED@ := by
  have partition := JointWheelRegionCounts.dart_count occurrence separated_guards.1
  have original_count : Nat.card graph.Dart = @DARTS@ := by
    rw [Nat.card_eq_fintype_card]; exact darts
  rw [removed_darts, original_count] at partition
  change Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} + @REMOVED@ =
    @DARTS@ at partition
  omega

/-- This inhabited, colourable, two-piece spherical consumer uses the
one complete carrier witness for every reconstructed external port. -/
theorem actual_consumer : carrier.Planar ∧
    ∃ full : graph.Coloring Color,
      ∀ x, (∀ i j, x ≠ (occurrence i).petal j) → full x = colouring (quotient x) := by
  have geometry := JointWheelCarrierPlanar.planar_and_faithful rotation triangular sphere
    occurrence separated_guards.1 separated_guards.2 boundaries
  obtain ⟨C, full, observations, unchanged, _⟩ := JointWheelCarrierRepair.reconstruct
    rotation triangular sphere occurrence separated_guards.1 separated_guards.2 boundaries
      dartColour dart_colouring
  have same (w : JointWheelQuotient.Vertex occurrence separated_guards.1) : C w = colouring w := by
    obtain ⟨d, label⟩ := JointWheelCarrierPlanar.label_surjective rotation sphere
      occurrence separated_guards.1 w
    rw [← label]
    exact observations d
  exact ⟨geometry.1, full, fun x outside => (unchanged x outside).trans (same _)⟩

theorem strict_actual_darts : Nat.card {d : graph.Dart //
    QuotientDartGeometry.keep quotient d} < Nat.card graph.Dart :=
  JointWheelQuotient.strict_darts occurrence separated_guards.1 0

end
end FourColor.@NAME@
'''


def lean_text(data, name, title):
    graph, patches = data["graph"], data["patches"]
    size, width = len(graph["adjacency"]), len(patches[0]["petals"])
    profile = ("∀ i : Fin 2, ∃ j : Fin 6, graph.degree (petals i j) = 5 ∧\n"
               "    graph.degree (petals i (j + 1)) = 5 ∧ free i j = free i (j + 1) ∧\n"
               "    ∀ k : Fin 6, k ≠ j → k ≠ j + 1 → graph.degree (petals i k) = 6"
               if width == 6 else
               "∀ (i : Fin 2) (j : Fin 8), graph.degree (petals i j) = 6")
    assert all(v < 256 for v in graph["adjacency"])
    adjacency_bytes = "\n".join(
        f"  | {v} => ByteArray.mk #[" + ", ".join(map(str, graph["stars"][v])) + "]"
        for v in range(size))
    replacements = dict(NAME=name, TITLE=title, SIZE=str(size), WIDTH=str(width),
        PARAMETER=str(width - 2), OUTER=str(graph["stars"][0][0]),
        ADJ_BYTES=adjacency_bytes,
        ROWS="\n".join(f'  | {v} => "' + " ".join(map(str, graph["stars"][v])) + '\\n"'
                         for v in range(size)),
        PARENT=vec(data["parent"]), RANK=vec(data["rank"]), LEVEL=vec(data["level"]),
        HUBS=vec(p["hub"] for p in patches), PETALS=matrix(p["petals"] for p in patches),
        HATS=vec("[" + ", ".join(map(str, p["hats"])) + "]" for p in patches),
        FREE=matrix(p["free"] for p in patches), BPARENT=matrix(data["boundary_parent"]),
        BRANK=matrix(data["boundary_rank"]), COLOURS=vec(f".c{x}" for x in data["base"]),
        DARTS=str(data["darts"]), REMOVED=str(data["darts"] - data["retained_darts"]),
        RETAINED=str(data["retained_darts"]), PROFILE=profile,
        CLUSTER=str(sum(len(p["cluster"]) for p in patches)),
        QUOTIENT=str(data["smaller_vertices"]))
    text = TEMPLATE
    for key, value in replacements.items():
        text = text.replace("@" + key + "@", value)
    assert "@" not in text
    return text


def negative_controls(data):
    """Check why overlap and an extra retained-hat edge are excluded."""
    patch = data["patches"][0]
    support = patch["cluster"] | set(patch["free"])
    assert not support.isdisjoint(support)
    hats = patch["hats"]
    first, last = next((v, w) for v in hats for w in hats
                       if v < w and w not in data["graph"]["adjacency"][v])
    # Adding this edge leaves the old quotient and its colouring unchanged:
    # both endpoints contract to the same label. Its lifted endpoints have
    # the same colour, so omitting hat independence would be unsound.
    assert data["base"][first] == data["base"][last]
    assert data["full"][first] == data["full"][last]
    bad_adjacency = {v: set(neighbours)
                     for v, neighbours in data["graph"]["adjacency"].items()}
    bad_adjacency[first].add(last)
    bad_adjacency[last].add(first)
    assert any(data["full"][v] == data["full"][w]
               for v in bad_adjacency for w in bad_adjacency[v])
    return dict(duplicated_support_rejected=True,
                added_hat_edge=[first, last],
                hat_edge_would_break_reconstruction=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the two Lean consumers")
    args = parser.parse_args()
    reports = []
    for name, n, pairs, different, title in [
        ("JointWheelPairedExample", 6, [0], False, "Two simultaneous six-wheels with pentagon pairs"),
        ("JointWheelEightExample", 8, [], True, "Two simultaneous degree-eight matched wheels")]:
        data = example(n, pairs, different)
        text = lean_text(data, name, title)
        if args.write:
            (LEAN / (name + ".lean")).write_text(text)
        elif (LEAN / (name + ".lean")).read_text() != text:
            raise SystemExit(f"Stale generated consumer: {name}")
        reports.append(dict(module=name, vertices=len(data["graph"]["adjacency"]),
            quotient_vertices=data["smaller_vertices"], wheels=2,
            hub_degrees=[n, n], pentagon_pairs=pairs, hub_distance=6,
            original_darts=data["darts"], retained_darts=data["retained_darts"],
            degree_histogram=dict(Counter(map(len, data["graph"]["adjacency"].values()))),
            complete_joint_colouring_checked=True, whole_reconstruction_checked=True,
            open_boundaries_connected=True, bounded_discovery_nodes=data["search_nodes"],
            negative_controls=negative_controls(data)))
    print(json.dumps(dict(scope="Program checks; Lean interpretation checked separately", examples=reports),
                     indent=2))


if __name__ == "__main__":
    main()
