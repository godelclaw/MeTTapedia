/* Independent exhaustive ribbon-state obstruction checker.
 * Mathematical strand convention: Baldridge--McCarty, arXiv:2412.18558v1.
 * This is a separate state-enumerating verifier, not the corner-domain search.
 * Input: labels edges arcs interactions max_changed; ordered edge quadruples;
 * arc rows (zero-based endpoints, original colour 0..2); interaction arc pairs.
 * With max_changed=-1, all exterior colours are free and interaction indices
 * beyond the arcs refer to additional closed outside circles.
 * All twist masks and all compatible face colourings are examined until an
 * extension is found. For max_changed>=0 outside arc colours may only stay
 * fixed or become 3. The absolute mode leaves all outside colours free.
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_LABELS = 128, MAX_EDGES = 48, MAX_ARCS = 16 };
static int nl, ne, na, ni, max_changed;
static int edges[MAX_EDGES][4], arcs[MAX_ARCS][3];
static int interactions[MAX_ARCS * MAX_ARCS][2];
static int parent[MAX_LABELS], face[MAX_LABELS], nf;
static unsigned domain[MAX_LABELS];
static uint64_t adjacent[MAX_LABELS];
static int colours[MAX_LABELS], weight[MAX_LABELS];
static unsigned long long visits;
static int absolute, closed_count;

static int root(int a) {
    while (parent[a] != a) {
        parent[a] = parent[parent[a]];
        a = parent[a];
    }
    return a;
}

static void join(int a, int b) {
    a = root(a); b = root(b);
    if (a != b) parent[a] = b;
}

static int colour_faces(int done, int changed) {
    ++visits;
    if (done == nf) return 1;
    int best = -1, size = 5;
    unsigned options = 0;
    for (int v = 0; v < nf; ++v) {
        if (colours[v] >= 0) continue;
        unsigned allowed = domain[v];
        if (changed + weight[v] > max_changed) allowed &= 7;
        uint64_t ns = adjacent[v];
        while (ns) {
            int w = __builtin_ctzll(ns); ns &= ns - 1;
            if (colours[w] >= 0) allowed &= ~(1u << colours[w]);
        }
        int n = __builtin_popcount(allowed);
        if (!n) return 0;
        if (n < size) { best = v; size = n; options = allowed; }
    }
    while (options) {
        int c = __builtin_ctz(options); options &= options - 1;
        colours[best] = c;
        if (colour_faces(done + 1, changed + (c == 3 ? weight[best] : 0))) return 1;
    }
    colours[best] = -1;
    return 0;
}

static int add_adjacency(int a, int b) {
    if (a == b) return 0;
    adjacent[a] |= UINT64_C(1) << b;
    adjacent[b] |= UINT64_C(1) << a;
    return 1;
}

int main(void) {
    if (scanf("%d%d%d%d%d", &nl, &ne, &na, &ni, &max_changed) != 5) return 2;
    assert(nl > 0 && nl < MAX_LABELS && ne > 0 && ne <= MAX_EDGES);
    assert(na > 0 && na <= MAX_ARCS && ni >= 0 && ni < MAX_ARCS * MAX_ARCS);
    absolute = max_changed == -1;
    assert(absolute || (max_changed >= 0 && max_changed <= na));
    if (absolute) max_changed = na;
    for (int e = 0; e < ne; ++e) for (int j = 0; j < 4; ++j) {
        assert(scanf("%d", &edges[e][j]) == 1);
        assert(edges[e][j] > 0 && edges[e][j] <= nl);
    }
    for (int a = 0; a < na; ++a) for (int j = 0; j < 3; ++j)
        assert(scanf("%d", &arcs[a][j]) == 1);
    for (int a = 0; a < na; ++a) {
        assert(arcs[a][0] >= 0 && arcs[a][0] < 2*na);
        assert(arcs[a][1] >= 0 && arcs[a][1] < 2*na);
        assert(arcs[a][2] >= 0 && arcs[a][2] < 3);
    }
    for (int i = 0; i < ni; ++i) for (int j = 0; j < 2; ++j) {
        assert(scanf("%d", &interactions[i][j]) == 1);
        assert(interactions[i][j] >= 0 && interactions[i][j] < (absolute ? MAX_ARCS : na));
        if (interactions[i][j] >= na && interactions[i][j] - na + 1 > closed_count)
            closed_count = interactions[i][j] - na + 1;
    }
    assert(nl + closed_count < MAX_LABELS);
    uint64_t count = UINT64_C(1) << ne, bridge_free = 0, outside_bridges = 0;
    for (uint64_t state = 0; state < count; ++state) {
        for (int a = 0; a <= nl + closed_count; ++a) parent[a] = a;
        for (int e = 0; e < ne; ++e) {
            int a = edges[e][0], b = edges[e][1], c = edges[e][2], d = edges[e][3];
            if ((state >> e) & 1) { join(a, c); join(b, d); }
            else { join(a, d); join(b, c); }
        }
        for (int a = 0; a < na; ++a) join(arcs[a][0] + 1, arcs[a][1] + 1);
        int ids[MAX_LABELS];
        for (int a = 0; a <= nl + closed_count; ++a) ids[a] = -1;
        nf = 0;
        for (int a = 1; a <= nl + closed_count; ++a) {
            int r = root(a);
            if (ids[r] < 0) ids[r] = nf++;
            face[a] = ids[r];
        }
        assert(nf < 64);
        for (int v = 0; v < nf; ++v) {
            adjacent[v] = 0; domain[v] = 15; weight[v] = 0; colours[v] = -1;
        }
        int proper = 1;
        for (int e = 0; e < ne; ++e)
            proper &= add_adjacency(face[edges[e][0]], face[edges[e][1]]);
        if (!proper) continue;
        ++bridge_free;
        for (int i = 0; i < ni; ++i) {
            int ar = interactions[i][0], br = interactions[i][1];
            int a = face[ar < na ? arcs[ar][0] + 1 : nl + 1 + ar - na];
            int b = face[br < na ? arcs[br][0] + 1 : nl + 1 + br - na];
            proper &= add_adjacency(a, b);
        }
        if (!proper) { ++outside_bridges; continue; }
        for (int a = 0; a < na && !absolute; ++a) {
            int v = face[arcs[a][0] + 1];
            domain[v] &= (1u << arcs[a][2]) | 8;
            ++weight[v];
        }
        if (colour_faces(0, 0)) {
            printf("{\"extension\":true,\"state\":%llu,\"examined\":%llu,\"visits\":%llu}\n",
                   (unsigned long long)state, (unsigned long long)(state+1), visits);
            return 0;
        }
    }
    printf("{\"extension\":false,\"examined\":%llu,\"states_without_topological_bridge\":%llu,\"outside_topological_bridges\":%llu,\"free_exterior_colours\":%s,\"visits\":%llu}\n",
           (unsigned long long)count, (unsigned long long)bridge_free,
           (unsigned long long)outside_bridges, absolute ? "true" : "false", visits);
    return 0;
}
