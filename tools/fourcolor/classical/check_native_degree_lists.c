/* Independent finite check for the sparse degree-list control.
 * Input: 42 adjacency bitmasks, in vertex order. No colourings are read.
 * Default mode checks maximal independent sets containing vertex18;
 * argument "all" checks every such independent set.
 */
#include <stdint.h>
#include <stdio.h>

#define N 42
static uint64_t adjacency[N], compatible[N];
static uint64_t full, core_neighbours, active;
static unsigned long long sets_checked, non_gallai, mask_sum, mask_xor;
static int discovered[N], low[N], clock_tick;
static int edge_u[N * N], edge_v[N * N], edge_count, bad_block;

static int cardinality(uint64_t mask) {
    return __builtin_popcountll(mask);
}

/* Called only for nonempty masks. */
static int first(uint64_t mask) {
    return __builtin_ctzll(mask);
}

static void finish_block(int u, int v) {
    uint64_t members = 0;
    int edges = 0, degree[N] = {0};
    while (edge_count) {
        int a = edge_u[--edge_count], b = edge_v[edge_count];
        members |= (1ULL << a) | (1ULL << b);
        degree[a]++;
        degree[b]++;
        edges++;
        if (a == u && b == v)
            break;
    }
    int vertices = cardinality(members);
    int odd_cycle = vertices % 2 == 1 && edges == vertices;
    for (uint64_t rest = members; rest; rest &= rest - 1) {
        if (degree[first(rest)] != 2)
            odd_cycle = 0;
    }
    if (edges != vertices * (vertices - 1) / 2 && !odd_cycle)
        bad_block = 1;
}

static void blocks(int u, int parent) {
    discovered[u] = low[u] = ++clock_tick;
    for (uint64_t rest = adjacency[u] & active; rest; rest &= rest - 1) {
        int v = first(rest);
        if (!discovered[v]) {
            edge_u[edge_count] = u;
            edge_v[edge_count++] = v;
            blocks(v, u);
            if (low[v] < low[u])
                low[u] = low[v];
            if (low[v] >= discovered[u])
                finish_block(u, v);
        } else if (v != parent && discovered[v] < discovered[u]) {
            edge_u[edge_count] = u;
            edge_v[edge_count++] = v;
            if (discovered[v] < low[u])
                low[u] = discovered[v];
        }
    }
}

static void inspect(uint64_t rigid) {
    sets_checked++;
    mask_sum += rigid;
    mask_xor ^= rigid;
    active = 0;
    for (int v = 0; v < N; v++) {
        if (!(rigid & (1ULL << v)) &&
            cardinality(adjacency[v] & rigid) >= cardinality(adjacency[v]) - 3)
            active |= 1ULL << v;
        discovered[v] = low[v] = 0;
    }
    clock_tick = edge_count = bad_block = 0;
    for (uint64_t rest = active & core_neighbours; rest; rest &= rest - 1) {
        int v = first(rest);
        if (!discovered[v])
            blocks(v, -1);
    }
    if (bad_block)
        non_gallai++;
}

/* Bron--Kerbosch on the compatibility graph enumerates maximal sets. */
static void maximal_sets(uint64_t rigid, uint64_t possible, uint64_t excluded) {
    if (!possible && !excluded) {
        inspect(rigid);
        return;
    }
    int pivot = -1, best = -1;
    for (uint64_t rest = possible | excluded; rest; rest &= rest - 1) {
        int v = first(rest), score = cardinality(possible & compatible[v]);
        if (score > best) {
            best = score;
            pivot = v;
        }
    }
    uint64_t candidates = possible & (pivot < 0 ? full : ~compatible[pivot]);
    while (candidates) {
        int v = first(candidates);
        uint64_t bit = 1ULL << v;
        candidates &= ~bit;
        maximal_sets(rigid | bit, possible & compatible[v], excluded & compatible[v]);
        possible &= ~bit;
        excluded |= bit;
    }
}

/* Ordered subset recursion visits every independent set exactly once. */
static void all_sets(uint64_t rigid, uint64_t possible) {
    inspect(rigid);
    while (possible) {
        int v = first(possible);
        uint64_t bit = 1ULL << v;
        possible &= ~bit;
        all_sets(rigid | bit, possible & compatible[v]);
    }
}

int main(int argc, char **argv) {
    full = (1ULL << N) - 1;
    for (int v = 0; v < N; v++) {
        unsigned long long row;
        if (scanf("%llu", &row) != 1 || (row & ~full))
            return 2;
        adjacency[v] = (uint64_t)row;
    }
    core_neighbours = adjacency[18];
    for (int v = 0; v < N; v++) {
        if (adjacency[v] & (1ULL << v))
            return 3;
        for (uint64_t rest = adjacency[v]; rest; rest &= rest - 1) {
            if (!(adjacency[first(rest)] & (1ULL << v)))
                return 4;
        }
        compatible[v] = full & ~adjacency[v] & ~(1ULL << v);
    }
    uint64_t core = 1ULL << 18, possible = full & ~core & ~core_neighbours;
    if (argc > 1 && argv[1][0] == 'a')
        all_sets(core, possible);
    else
        maximal_sets(core, possible, 0);
    printf("{\"independent_sets\":%llu,\"non_gallai_components\":%llu,"
           "\"mask_sum\":%llu,\"mask_xor\":%llu}\n",
           sets_checked, non_gallai, mask_sum, mask_xor);
    return 0;
}
