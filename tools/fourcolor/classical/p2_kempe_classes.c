/* Enumerate complete six-port exterior Tait fields and their Kempe classes.
 * Input: "6 vertices internal_edges", then endpoint pairs, then six port owners.
 * Every current two-colour component is switched, including closed components.
 * A fixed cubic star removes only the six global palette permutations. Such
 * permutations are themselves obtained by switching all components of a pair.
 * The literal P2 rim and zigzag path are enumerated independently below.
 * This is a finite program check, not a proof of the universal P2 contract.
 */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_EDGES 192
#define STATE_WORDS 6
#define PORTS 6
#define BOUNDARY_WORDS 729

static int nv, ne, count_edges, labelled;
static int eu[MAX_EDGES], ev[MAX_EDGES];
static int incidence[MAX_EDGES][3], degree[MAX_EDGES], edge_order[MAX_EDGES];
static int root_edges[3], locked[MAX_EDGES], used[MAX_EDGES];
static uint64_t current[STATE_WORDS], *states, *table;
static long state_count, state_capacity, state_limit, table_size, *parent;
static unsigned char path_words[BOUNDARY_WORDS], rim_words[BOUNDARY_WORDS];

static void fail(const char *message, int code) {
    fprintf(stderr, "%s\n", message);
    exit(code);
}

static void *allocate(size_t count, size_t width) {
    void *result = calloc(count ? count : 1, width);
    if (!result) fail("allocation failed", 1);
    return result;
}

static int color(const uint64_t *state, int edge) {
    return (int)((state[edge >> 5] >> ((edge & 31) * 2)) & 3U);
}

static void set_color(uint64_t *state, int edge, int value) {
    unsigned shift = (unsigned)(edge & 31) * 2;
    state[edge >> 5] = (state[edge >> 5] & ~(UINT64_C(3) << shift)) |
        ((uint64_t)value << shift);
}

static void normalize(uint64_t *state) {
    int rename[3];
    if (labelled) return;
    for (int k = 0; k < 3; ++k) rename[color(state, root_edges[k])] = k;
    for (int e = 0; e < count_edges; ++e) set_color(state, e, rename[color(state, e)]);
}

static uint64_t hash_state(const uint64_t *state) {
    uint64_t value = UINT64_C(1469598103934665603);
    for (int k = 0; k < STATE_WORDS; ++k) {
        value ^= state[k];
        value *= UINT64_C(1099511628211);
        value ^= value >> 29;
    }
    return value;
}

static long lookup(const uint64_t *state) {
    long slot = (long)(hash_state(state) & (uint64_t)(table_size - 1));
    while (table[slot]) {
        long index = (long)table[slot] - 1;
        if (!memcmp(states + index * STATE_WORDS, state, sizeof current)) return index;
        slot = (slot + 1) & (table_size - 1);
    }
    return -1;
}

static void record_state(void) {
    if (state_count == state_limit) fail("state cap reached; enumeration incomplete", 2);
    if (lookup(current) >= 0) fail("duplicate state in enumeration", 3);
    if (state_count == state_capacity) {
        long next = state_capacity ? 2 * state_capacity : 1024;
        if (next > state_limit) next = state_limit;
        void *larger = realloc(states, (size_t)next * sizeof current);
        if (!larger) fail("state allocation failed", 1);
        states = larger;
        state_capacity = next;
    }
    memcpy(states + state_count * STATE_WORDS, current, sizeof current);
    long slot = (long)(hash_state(current) & (uint64_t)(table_size - 1));
    while (table[slot]) slot = (slot + 1) & (table_size - 1);
    table[slot] = (uint64_t)++state_count;
}

static void enumerate(int at) {
    if (at == count_edges) { record_state(); return; }
    int e = edge_order[at], u = eu[e], v = ev[e];
    if (locked[e]) { enumerate(at + 1); return; }
    for (int c = 0; c < 3; ++c) {
        int bit = 1 << c;
        if ((used[u] & bit) || (v >= 0 && (used[v] & bit))) continue;
        used[u] |= bit;
        if (v >= 0) used[v] |= bit;
        set_color(current, e, c);
        enumerate(at + 1);
        used[u] &= ~bit;
        if (v >= 0) used[v] &= ~bit;
    }
}

static long representative(long index) {
    while (parent[index] != index) {
        parent[index] = parent[parent[index]];
        index = parent[index];
    }
    return index;
}

static void join(long a, long b) {
    a = representative(a); b = representative(b);
    if (a < b) parent[b] = a;
    if (b < a) parent[a] = b;
}

/* Each patch edge is assigned directly; all three colours must occur at
 * every vertex after including its prescribed boundary incidences. */
static int patch_nv, patch_ne, patch_used[8];
static int patch_u[9], patch_v[9], patch_ports[6];
static unsigned char *patch_output;

static void assign_ports(int port, int word, int power) {
    if (port == PORTS) {
        for (int v = 0; v < patch_nv; ++v) if (patch_used[v] != 7) return;
        patch_output[word] = 1;
        return;
    }
    int v = patch_ports[port];
    for (int c = 0; c < 3; ++c) if (!(patch_used[v] & (1 << c))) {
        patch_used[v] |= 1 << c;
        assign_ports(port + 1, word + c * power, power * 3);
        patch_used[v] &= ~(1 << c);
    }
}

static void patch_edges(int at) {
    if (at == patch_ne) { assign_ports(0, 0, 1); return; }
    int u = patch_u[at], v = patch_v[at];
    for (int c = 0; c < 3; ++c) if (!((patch_used[u] | patch_used[v]) & (1 << c))) {
        patch_used[u] |= 1 << c; patch_used[v] |= 1 << c;
        patch_edges(at + 1);
        patch_used[u] &= ~(1 << c); patch_used[v] &= ~(1 << c);
    }
}

static void literal_words(int expanded) {
    static const int old_ports[6] = {0, 2, 3, 3, 1, 0};
    static const int new_ports[6] = {0, 2, 3, 4, 6, 7};
    patch_nv = expanded ? 8 : 4; patch_ne = expanded ? 9 : 3;
    patch_output = expanded ? rim_words : path_words;
    memset(patch_used, 0, sizeof patch_used);
    memcpy(patch_ports, expanded ? new_ports : old_ports, sizeof patch_ports);
    for (int e = 0; e < patch_ne; ++e) {
        patch_u[e] = e; patch_v[e] = expanded ? (e + 1) % 8 : e + 1;
    }
    if (expanded) { patch_u[8] = 1; patch_v[8] = 5; }
    patch_edges(0);
}

static void add_incidence(int vertex, int e) {
    if (vertex < 0 || vertex >= nv || degree[vertex] == 3) fail("invalid cubic incidence", 1);
    incidence[vertex][degree[vertex]++] = e;
}

int main(int argc, char **argv) {
    if (argc < 3 || argc > 4) fail("usage: p2_kempe_classes instance state_cap [--labelled]", 1);
    char *end;
    errno = 0; state_limit = strtol(argv[2], &end, 10);
    if (errno || *end || state_limit < 1 || state_limit > 100000000)
        fail("invalid state cap", 1);
    labelled = argc == 4;
    if (labelled && strcmp(argv[3], "--labelled")) fail("unknown option", 1);
    FILE *input = fopen(argv[1], "r");
    int ports;
    if (!input || fscanf(input, "%d%d%d", &ports, &nv, &ne) != 3 || ports != PORTS ||
        nv < 1 || nv > MAX_EDGES || ne < 0 || ne > MAX_EDGES - PORTS)
        fail("invalid instance header", 1);
    count_edges = ne + PORTS;
    for (int e = 0; e < ne; ++e) {
        if (fscanf(input, "%d%d", &eu[e], &ev[e]) != 2 || eu[e] == ev[e])
            fail("invalid internal edge", 1);
        for (int f = 0; f < e; ++f)
            if ((eu[f] == eu[e] && ev[f] == ev[e]) || (eu[f] == ev[e] && ev[f] == eu[e]))
                fail("duplicate internal edge", 1);
        add_incidence(eu[e], e); add_incidence(ev[e], e);
    }
    for (int e = ne; e < count_edges; ++e) {
        if (fscanf(input, "%d", &eu[e]) != 1) fail("missing boundary incidence", 1);
        ev[e] = -1; add_incidence(eu[e], e);
    }
    if (fscanf(input, "%d", &ports) != EOF) fail("trailing instance data", 1);
    fclose(input);
    for (int v = 0; v < nv; ++v) if (degree[v] != 3) fail("noncubic exterior vertex", 1);
    int seen_vertex[MAX_EDGES] = {0}, seen_edge[MAX_EDGES] = {0};
    int queue[MAX_EDGES], head = 0, tail = 0, at = 0;
    seen_vertex[eu[ne]] = 1; queue[tail++] = eu[ne];
    while (head < tail) {
        int v = queue[head++];
        for (int k = 0; k < 3; ++k) {
            int e = incidence[v][k], w = eu[e] == v ? ev[e] : eu[e];
            if (!seen_edge[e]) { seen_edge[e] = 1; edge_order[at++] = e; }
            if (w >= 0 && !seen_vertex[w]) { seen_vertex[w] = 1; queue[tail++] = w; }
        }
    }
    if (tail != nv || at != count_edges) fail("exterior is disconnected", 1);
    table_size = 1;
    while (table_size < 2 * state_limit) table_size *= 2;
    table = allocate((size_t)table_size, sizeof *table);
    for (int k = 0; k < 3; ++k) {
        int e = incidence[eu[ne]][k]; root_edges[k] = e;
        if (labelled) continue;
        locked[e] = 1; set_color(current, e, k);
        used[eu[e]] |= 1 << k;
        if (ev[e] >= 0) used[ev[e]] |= 1 << k;
    }
    enumerate(0);
    literal_words(0); literal_words(1);
    parent = allocate((size_t)state_count, sizeof *parent);
    for (long s = 0; s < state_count; ++s) parent[s] = s;
    long moves = 0, nontrivial_moves = 0;
    for (long s = 0; s < state_count; ++s) {
        uint64_t *field = states + s * STATE_WORDS;
        for (int a = 0; a < 3; ++a) for (int b = a + 1; b < 3; ++b) {
            int seen[MAX_EDGES] = {0};
            for (int first = 0; first < count_edges; ++first) {
                int c = color(field, first);
                if ((c != a && c != b) || seen[first]) continue;
                int stack[MAX_EDGES], members[MAX_EDGES], size = 0, sp = 0;
                stack[sp++] = first; seen[first] = 1;
                while (sp) {
                    int e = stack[--sp]; members[size++] = e;
                    int ends[2] = {eu[e], ev[e]};
                    for (int z = 0; z < 2; ++z) if (ends[z] >= 0)
                        for (int k = 0; k < 3; ++k) {
                            int f = incidence[ends[z]][k], cf = color(field, f);
                            if (!seen[f] && (cf == a || cf == b)) { seen[f] = 1; stack[sp++] = f; }
                        }
                }
                uint64_t next[STATE_WORDS]; memcpy(next, field, sizeof next);
                for (int k = 0; k < size; ++k) set_color(next, members[k], a + b - color(field, members[k]));
                normalize(next);
                long target = lookup(next);
                if (target < 0) fail("current component switch missing from enumeration", 3);
                join(s, target); ++moves;
                if (s != target) ++nontrivial_moves;
            }
        }
    }
    unsigned char *has_path = allocate((size_t)state_count, 1), *has_rim = allocate((size_t)state_count, 1);
    long path_fields = 0, rim_fields = 0, classes = 0, failures = 0, classes_path = 0;
    for (long s = 0; s < state_count; ++s) {
        int word = 0, power = 1;
        for (int p = 0; p < PORTS; ++p) { word += power * color(states + s * STATE_WORDS, ne + p); power *= 3; }
        long r = representative(s);
        if (path_words[word]) { has_path[r] = 1; ++path_fields; }
        if (rim_words[word]) { has_rim[r] = 1; ++rim_fields; }
    }
    for (long s = 0; s < state_count; ++s) if (representative(s) == s) {
        ++classes;
        if (has_path[s]) { ++classes_path; if (!has_rim[s]) ++failures; }
    }
    int path_count = 0, rim_count = 0, common_count = 0;
    for (int w = 0; w < BOUNDARY_WORDS; ++w) {
        path_count += path_words[w]; rim_count += rim_words[w];
        common_count += path_words[w] && rim_words[w];
    }
    printf("{\"complete\":true,\"palette_normalized\":%s,\"exterior_vertices\":%d,"
           "\"internal_edges\":%d,\"ports\":6,\"fields\":%ld,\"component_moves\":%ld,"
           "\"nontrivial_moves\":%ld,\"classes\":%ld,\"path_fields\":%ld,\"rim_fields\":%ld,"
           "\"classes_meeting_path\":%ld,\"failed_classes\":%ld,\"path_words\":%d,"
           "\"rim_words\":%d,\"common_words\":%d}\n",
           labelled ? "false" : "true", nv, ne, state_count, moves, nontrivial_moves,
           classes, path_fields, rim_fields, classes_path, failures, path_count, rim_count, common_count);
    free(has_path); free(has_rim); free(parent); free(states); free(table);
    return failures ? 10 : 0;
}
